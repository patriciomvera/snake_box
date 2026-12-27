import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s17632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297978763947629002798) (lf 57349) (lf 57349)) (node (lf 4093992973) (lf 122609640030288) (lf 4093992973) (lf 4093992973)) (lf 942187) (lf 3342697)) (node (node (lf 13892722831) (lf 123159127523406) (lf 13892722831) (lf 13892722831)) (node (lf 134153036398740) (lf 7453223273088327909388) (lf 134153036398740) (lf 134153036398740)) (lf 1990771) (lf 7600743184681767469072)) (node (node (lf 1946378259) (lf 1004392886252634124) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 765702103586127908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 114852675792889672121417788) (lf 8855419019271705673744)) (node (node (lf 417827) (lf 1004411579695415334) (lf 417827) (lf 417827)) (node (lf 1089990970954113170) (lf 1062952873400860732) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3309861) (lf 92369446043676))) (node (node (node (lf 2483101701) (lf 123156980039726) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943849737030778894) (lf 1099000919121363032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 7047274567) (lf 3391869)) (node (node (lf 87970662170764) (lf 123159932829786) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136281) (lf 891789696731381772) (lf 66524279136281) (lf 66524279136281)) (lf 139104933028083) (lf 9297861653864642740240)) (node (node (lf 51131384569877) (lf 1004423672578670604) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630345) (lf 90166933454884) (lf 1630345) (lf 1630345)) (lf 2056415) (lf 6420223625954293252120)) (node (node (lf 100616656707719) (lf 105014769811498) (lf 100616656707719) (lf 100616656707719)) (lf 16711884953) (lf 3359035) (lf 117658213859356))) (node (node (node (lf 9740061028098481635332) (lf 8043708257722201391158) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 532521) (lf 8707493781512778776584) (lf 532521) (lf 532521)) (lf 15906726059) (lf 1080943082922598416)) (node (node (lf 1220629) (lf 9298239996915272777818) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1062926485121794060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2039929) (lf 9150368766067990708240)) (node (node (lf 1319055) (lf 1004421474092253204) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 1062942977796014122) (lf 15906463885) (lf 15906463885)) (lf 3187075) (lf 7084369463003828371480)) (node (node (lf 2751766537) (lf 122610311200824) (lf 2751766537) (lf 2751766537)) (lf 68725718605853) (lf 3244363) (lf 9297942731852075089960))) (node (node (node (lf 13624254603) (lf 9298276008120105762874) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9002857859474782650376) (lf 16308920467) (lf 16308920467)) (lf 16175194319) (lf 981890282822516800)) (node (node (lf 12282159239) (lf 891817738707189768) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 846758100785922068) (lf 16980091067) (lf 16980091067)) (lf 8389615707) (lf 9150449830861283524624)) (node (node (lf 2214797329) (lf 105014366961700) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192783) (lf 103359462211640) (lf 62128917192783) (lf 62128917192783)) (lf 3178773) (lf 123155503644696)) (node (node (lf 3959808043) (lf 1004421477447696454) (lf 3959808043) (lf 3959808043)) (lf 1827031) (lf 3408225) (lf 119858042454056)))) (node (node (node (node (lf 548869) (lf 9150422825756193669166) (lf 548869) (lf 548869)) (node (lf 303117) (lf 14966128720) (lf 303117) (lf 303117)) (lf 1892515) (lf 3482023)) (node (node (lf 13892968591) (lf 8855401038958056620110) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 8117306059743079727116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7718199347) (lf 8855121781696298680336)) (node (node (lf 10537361555) (lf 1004396184787566604) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 90166933258276) (lf 581699) (lf 581699)) (lf 139104664527069) (lf 9298167898639304491024)) (node (node (lf 1466531) (lf 1004421475300212774) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 1062952873401057340) (lf 47834326425623) (lf 47834326425623)) (lf 3359023) (lf 7600842270470639566876))) (node (node (node (lf 2617319431) (lf 8855446057362144362542) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 129755190755432) (lf 855780147877691534) (lf 855780147877691534)) (lf 16577781927) (lf 3383707)) (node (node (lf 3422724115) (lf 131956428636256) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 76972793724940) (lf 66524279021593) (lf 66524279021593)) (lf 2023543) (lf 7084306408210998558736)) (node (node (lf 86322065875085) (lf 1062972117002059788) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 8707854084876131860516) (lf 1663051) (lf 1663051)) (lf 1958111) (lf 7895963151853741735960)) (node (node (lf 8486322024707362447522) (lf 122607492530226) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 67626206978131) (lf 3350935) (lf 136349911810076))) (node (node (node (lf 9731907719) (lf 8855446061760190873654) (lf 9731907719) (lf 9731907719)) (node (lf 925761) (lf 6936714436824497684488) (lf 925761) (lf 925761)) (lf 9224444023324234301610) (lf 1080953530968047640)) (node (node (lf 10537312403) (lf 122609103093823) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 1098955282677825548) (lf 68723839311931) (lf 68723839311931)) (lf 70926621024313) (lf 7600878292670588829712)) (node (node (lf 1269903) (lf 1099000914557960212) (lf 1269903) (lf 1269903)) (node (lf 15906611341) (lf 8117414162626811232298) (lf 15906611341) (lf 15906611341)) (lf 3318163) (lf 102264782405656)) (node (node (lf 57727112224777) (lf 134155384815672) (lf 57727112224777) (lf 57727112224777)) (lf 16980353243) (lf 3457359) (lf 7084387486198430908456))) (node (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (node (lf 12685041813) (lf 6051198665889813790732) (lf 12685041813) (lf 12685041813)) (lf 16040714415) (lf 1008919577168183374)) (node (node (lf 31337759285257) (lf 105012487913480) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 1062930883168501780) (lf 16980091037) (lf 16980091037)) (lf 16980599019) (lf 8265069165716397735952)) (node (node (lf 6510092321) (lf 105014367158308) (lf 6510092321) (lf 6510092321)) (node (lf 1513271053890756686) (lf 1062952873400696888) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3326229) (lf 8855401009271242670104)) (node (node (lf 837765199679471754) (lf 1062958376529264710) (lf 837765199679471754) (lf 837765199679471754)) (lf 70925010313297) (lf 3514795) (lf 8265105207707556298792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855301942174068244526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 892941) (lf 1004421478253002834) (lf 892941) (lf 892941)) (lf 133056612319394) (lf 3309941)) (node (node (lf 5435957261) (lf 8855446074954330406990) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161174) (lf 6936723446222775697420) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577880275) (lf 6420169578360718196752)) (node (node (lf 14698111123) (lf 891817738975625228) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883271) (lf 846766895268331556) (lf 56630687883271) (lf 56630687883271)) (lf 1139548161054703836) (lf 6420169582758764707864)) (node (node (lf 1368103) (lf 1062972118746890278) (lf 1368103) (lf 1368103)) (lf 9076798002144061472918) (lf 3326259) (lf 9150368772665060474908))) (node (node (node (lf 13355786375) (lf 9298239972726016966702) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 6051162634893771505672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 13282160193960349040680) (lf 734172510832263184)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 7453331359479384997900) (lf 33539064487979) (lf 33539064487979)) (lf 16712130803) (lf 9150341744470226436112)) (node (node (lf 121508719730837) (lf 1004393986301149204) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519691862294538) (lf 91266444886054) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8658067553) (lf 6862972505321892069400)) (node (node (lf 2751782949) (lf 1062972119552196658) (lf 2751782949) (lf 2751782949)) (lf 9224371956933029675210) (lf 3547567) (lf 9298239962830412316700))) (node (node (node (lf 11342585993) (lf 8855301948771138011194) (lf 11342585993) (lf 11342585993)) (node (lf 11216124835161132302352) (lf 6936741458422261956616) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 139104396091627) (lf 783718705078321192)) (node (node (lf 3691192343) (lf 860277697908342792) (lf 3691192343) (lf 3691192343)) (node (lf 4362575901) (lf 8707601874500905631764) (lf 4362575901) (lf 4362575901)) (lf 136905708437720) (lf 9297978747454954586128)) (node (node (lf 1826967) (lf 1004396186398179364) (lf 1826967) (lf 1826967)) (node (lf 44535523106831) (lf 9002902914162754109482) (lf 44535523106831) (lf 44535523106831)) (lf 3211529) (lf 8043645190834743672856)) (node (node (lf 57728185999369) (lf 1004418178241675324) (lf 57728185999369) (lf 57728185999369)) (lf 1135030266232520860) (lf 3260753) (lf 7896071247040891846696))) (node (node (node (lf 10537279629) (lf 8265123235300205346880) (lf 10537279629) (lf 10537279629)) (node (lf 16443138197) (lf 666609716033650700) (lf 16443138197) (lf 16443138197)) (lf 7584194641) (lf 1080983768276009050)) (node (node (lf 84628054252200188107210772) (lf 1004423672310235144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516151) (lf 747687705076613156) (lf 516151) (lf 516151)) (lf 16846315707) (lf 117657408552976)) (node (node (lf 10805780625) (lf 1099000915631702052) (lf 10805780625) (lf 10805780625)) (node (lf 50033618214931) (lf 6979977272) (lf 50033618214931) (lf 50033618214931)) (lf 3391773) (lf 9298140881439586730008)) (node (node (lf 8633913991695749628042) (lf 1004418179181199434) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 106390194929471083827036192) (lf 3260771) (lf 8855446054063609479208)))) (node (node (node (node (lf 1335435) (lf 8855364992568851546158) (lf 1335435) (lf 1335435)) (node (lf 7315365901) (lf 1099000918718709842) (lf 7315365901) (lf 7315365901)) (lf 7852630117) (lf 3506553)) (node (node (lf 88520417976457) (lf 119861129461846) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 765688907835981836) (lf 35737953558553) (lf 35737953558553)) (lf 2007157) (lf 85771570872336)) (node (node (lf 1286173) (lf 105012756348940) (lf 1286173) (lf 1286173)) (node (lf 14430101703) (lf 846766896878944292) (lf 14430101703) (lf 14430101703)) (lf 1139544861982818492) (lf 8264843990133075312664)) (node (node (lf 88859811120682653817520134) (lf 891817740988891178) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 66526426882073) (lf 3178809) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (node (lf 925743) (lf 6936606350433440595976) (lf 925743) (lf 925743)) (lf 1925227) (lf 837748700024881168)) (node (node (lf 12013756563) (lf 9298167937122211463254) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 846753702739410956) (lf 138001394393259) (lf 138001394393259)) (lf 16577880247) (lf 7084333429808762830864)) (node (node (lf 8117414157133615939724) (lf 1004411578487455764) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1941707) (lf 846770192461004842) (lf 1941707) (lf 1941707)) (lf 8658034753) (lf 8264925054926368129048)) (node (node (lf 7046766631) (lf 14965932088) (lf 7046766631) (lf 7046766631)) (lf 9224371956382669815962) (lf 3293511) (lf 7600842277067709333544))) (node (node (node (lf 5033271307) (lf 119859250413626) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 846751502105542664) (lf 12282388627) (lf 12282388627)) (lf 1957999) (lf 1080963977066709046)) (node (node (lf 10268893319) (lf 860280996443275272) (lf 10268893319) (lf 10268893319)) (node (lf 12953559227) (lf 1098959680723943444) (lf 12953559227) (lf 12953559227)) (lf 16712106200) (lf 9150422809263519252496)) (node (node (lf 1318945) (lf 891817740586237988) (lf 1318945) (lf 1318945)) (node (lf 1071978770998051014) (lf 8117414167024857743410) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326217) (lf 113259898847256)) (node (node (lf 92919873962120) (lf 1099000917242314812) (lf 92919873962120) (lf 92919873962120)) (lf 778327) (lf 3424599) (lf 9150449844055423057960))) (node (node (node (lf 5301985295) (lf 9298239982621621616704) (lf 5301985295) (lf 5301985295)) (node (lf 16443023509) (lf 6272631652368769122316) (lf 16443023509) (lf 16443023509)) (lf 16175186156) (lf 6420151563962208682000)) (node (node (lf 7969714099905612644488) (lf 1062972116733624328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564855) (lf 7305676355290286866468) (lf 1564855) (lf 1564855)) (lf 68727329366109) (lf 136349106503696)) (node (node (lf 15101075617) (lf 105014500982822) (lf 15101075617) (lf 15101075617)) (node (lf 133605092909203) (lf 1099008059235991608) (lf 133605092909203) (lf 133605092909203)) (lf 3490079) (lf 9150666008041444212760)) (node (node (lf 892971) (lf 122609103339594) (lf 892971) (lf 892971)) (lf 123709958062240) (lf 3211625) (lf 6863008546213539004462))))) (node (node (node (node (node (lf 90117) (lf 7600896323561772761134) (lf 90117) (lf 90117)) (node (lf 7315365931) (lf 122610042732624) (lf 7315365931) (lf 7315365931)) (lf 106994141370981130044981282) (lf 3244397)) (node (node (lf 11745222795) (lf 131955220676686) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 738667310071709708) (lf 31339772796967) (lf 31339772796967)) (lf 7852679251) (lf 83572547584016)) (node (node (lf 1946378251) (lf 860278797688422412) (lf 1946378251) (lf 1946378251)) (node (lf 12953567420) (lf 8707628904894762926116) (lf 12953567420) (lf 12953567420)) (lf 114852675792886373586534460) (lf 9150566924451595370512)) (node (node (lf 1351843) (lf 105014501179430) (lf 1351843) (lf 1351843)) (node (lf 1761367) (lf 8707836083671761879100) (lf 1761367) (lf 1761367)) (lf 3162407) (lf 8855193845887406506012))) (node (node (node (lf 1409392645) (lf 131953073193006) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 122610311299164) (lf 96218744414351) (lf 96218744414351)) (lf 7047274535) (lf 3416479)) (node (node (lf 87970662170760) (lf 131956025983066) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953443865) (lf 909804095509299212) (lf 35737953443865) (lf 35737953443865)) (lf 16712114419) (lf 6420223621556246741008)) (node (node (lf 51131384569869) (lf 105012756545548) (lf 51131384569869) (lf 51131384569869)) (node (lf 14564253833) (lf 1062939679261327396) (lf 14564253833) (lf 14564253833)) (lf 2023663) (lf 6715371531134182948888)) (node (node (lf 127005875314855) (lf 122606955855914) (lf 127005875314855) (lf 127005875314855)) (lf 1117015867454570648) (lf 3391803) (lf 119857237147676))) (node (node (node (lf 9740061028098951421958) (lf 8855364996966898057270) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 335889) (lf 9002641686692668473352) (lf 335889) (lf 335889)) (lf 16040943787) (lf 1080953530431176720)) (node (node (lf 15944596496403) (lf 9150666047623862812768) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227823600260169882) (lf 1098955282677628940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66528306077785) (lf 9297942718657935556624)) (node (node (lf 1564833) (lf 1004423673115541524) (lf 1564833) (lf 1564833)) (node (lf 1941725) (lf 7305757423382114566186) (lf 1941725) (lf 1941725)) (lf 3195139) (lf 8043600154838469885976)) (node (node (lf 7046766629) (lf 14966128696) (lf 7046766629) (lf 7046766629)) (lf 68725987057693) (lf 3260747) (lf 7084369471799921393704))) (node (node (node (lf 11476787339) (lf 113262583201856) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 74773770665992) (lf 102816619585683) (lf 102816619585683)) (lf 16175194287) (lf 1008911880586788928)) (node (node (lf 14429905047) (lf 1004411577682149384) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 8707709960891962720276) (lf 12953559197) (lf 12953559197)) (lf 8389615675) (lf 9298023783451228373008)) (node (node (lf 4362346521) (lf 122606553006116) (lf 4362346521) (lf 4362346521)) (node (lf 53331750412305) (lf 972880879511109688) (lf 53331750412305) (lf 53331750412305)) (lf 3195157) (lf 131951596797976)) (node (node (lf 102816082649227) (lf 1004423676470984774) (lf 102816082649227) (lf 102816082649227)) (lf 1827023) (lf 3440993) (lf 123156577386536)))) (node (node (node (node (lf 90119) (lf 7600923345159537033262) (lf 90119) (lf 90119)) (node (lf 892965) (lf 129755190755408) (lf 892965) (lf 892965)) (lf 1990891) (lf 3506545)) (node (node (lf 1187857) (lf 8265123242996786741326) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 738667311682322444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577896691) (lf 9150269686876188377104)) (node (node (lf 10537361547) (lf 1004400582834143244) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1062939679261130788) (lf 614467) (lf 614467)) (lf 139104664527037) (lf 9150666003643397701648)) (node (node (lf 1351717) (lf 1004423674323501094) (lf 1351717) (lf 1351717)) (node (lf 103367511432038939215151126) (lf 1098981670956892220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326257) (lf 95667980976156))) (node (node (node (lf 4764803079) (lf 9150593962542034059310) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 129757338239080) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15503777959) (lf 3408255)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (node (lf 11511056563710617518104) (lf 1062926485121597452) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 8121147479) (lf 7600815242275805528080)) (node (node (lf 103914386186381) (lf 1099000914021089292) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081278475) (lf 1062939679261524004) (lf 50033081278475) (lf 50033081278475)) (lf 1958079) (lf 8264898033328603856920)) (node (node (lf 8486322021408760414342) (lf 1004418177570586674) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 51133398278171) (lf 3408193) (lf 138548935098396))) (node (node (node (lf 11342520455) (lf 9150666024534118629430) (lf 11342520455) (lf 11342520455)) (node (lf 925713) (lf 738665112659066888) (lf 925713) (lf 925713)) (lf 1941613) (lf 783715955829489692)) (node (node (lf 10537345173) (lf 860264503768612872) (lf 10537345173) (lf 10537345173)) (node (lf 4094124061) (lf 9003074034455920082956) (lf 4094124061) (lf 4094124061)) (lf 66527500640313) (lf 8264961079325340647440)) (node (node (lf 1826971) (lf 860278799299035172) (lf 1826971) (lf 1826971)) (node (lf 129757137682572) (lf 846770195413827626) (lf 129757137682572) (lf 129757137682572)) (lf 3326211) (lf 8043618169236979400728)) (node (node (lf 3825541129) (lf 1004411581171810364) (lf 3825541129) (lf 3825541129)) (lf 16980386013) (lf 3490127) (lf 8855274917277769089064))) (node (node (node (lf 1946296333) (lf 131954281152576) (lf 1946296333) (lf 1946296333)) (node (lf 16443220147) (lf 6272559594774731063308) (lf 16443220147) (lf 16443220147)) (lf 1974385) (lf 1080977167783411747)) (node (node (lf 48929945329673) (lf 122604673957896) (lf 48929945329673) (lf 48929945329673)) (node (lf 1135012671898730652) (lf 747687701855387684) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16980599003) (lf 8855364976076177129488)) (node (node (lf 10805813393) (lf 122606553202724) (lf 10805813393) (lf 10805813393)) (node (lf 1513271052884099088) (lf 1098981670956531768) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3375385) (lf 8265123213309972791320)) (node (node (lf 1053944579064422562) (lf 1062972120894373958) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 53332555735073) (lf 3539297) (lf 8855401018067335692328)))) (node (node (node (node (lf 1138823) (lf 9150449847353957941294) (lf 1138823) (lf 1138823)) (node (lf 4093943821) (lf 1004423677276291154) (lf 4093943821) (lf 4093943821)) (lf 7315726437) (lf 3252619)) (node (node (lf 5435957257) (lf 9150593980134220103758) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 765688906225369100) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16846315731) (lf 6715317483540607893520)) (node (node (lf 12550627467) (lf 1004411577950584844) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 7748479277853414228004) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1139548161054703804) (lf 7084252369413516525592)) (node (node (lf 56628540203047) (lf 1098983323579875366) (lf 56628540203047) (lf 56628540203047)) (lf 1777753) (lf 3359031) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 9298276001523035996206) (lf 11208351879) (lf 11208351879)) (node (lf 385065) (lf 6272523563778688778248) (lf 385065) (lf 385065)) (lf 13282196222757368004648) (lf 756694357259911184)) (node (node (lf 14161191059) (lf 8265123247394833252438) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 846753701128798220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16712130791) (lf 9297915697060171284496)) (node (node (lf 6936696433977169445004) (lf 1004396185324437524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698504331) (lf 8117414160427787976742) (lf 14698504331) (lf 14698504331)) (lf 8658067521) (lf 7084333434206809341976)) (node (node (lf 22542605918217) (lf 122608163455032) (lf 22542605918217) (lf 22542605918217)) (lf 8191345281055680184474) (lf 3162439) (lf 6715398561528040243240))) (node (node (node (lf 11342651529) (lf 9150449853951027707962) (lf 11342651529) (lf 11342651529)) (node (lf 1466419) (lf 846751500763332616) (lf 1466419) (lf 1466419)) (lf 16175177963) (lf 864783498371137576)) (node (node (lf 5838675991) (lf 1004392885984198664) (lf 5838675991) (lf 5838675991)) (node (lf 8389140541) (lf 8707628896098669903892) (lf 8389140541) (lf 8389140541)) (lf 16712122612) (lf 7600896307069098344464)) (node (node (lf 1564815) (lf 122606552809508) (lf 1564815) (lf 1564815)) (node (lf 43435743043599) (lf 1062942977796210730) (lf 43435743043599) (lf 43435743043599)) (lf 3227913) (lf 8265006119719660945432)) (node (node (lf 92919941079177) (lf 1004423675799896124) (lf 92919941079177) (lf 92919941079177)) (lf 1826911) (lf 3293521) (lf 8043645199630836695080))) (node (node (node (lf 85771571798154) (lf 8855419045659984740416) (lf 85771571798154) (lf 85771571798154)) (node (lf 12684927125) (lf 666609717644263436) (lf 12684927125) (lf 12684927125)) (lf 7584161873) (lf 1080987066810892384)) (node (node (lf 84628054252200188107210760) (lf 105012488110088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 8707610890496253411364) (lf 516143) (lf 516143)) (lf 16846250203) (lf 119856431841296)) (node (node (lf 12953329817) (lf 860280998456541222) (lf 12953329817) (lf 12953329817)) (node (lf 63228026183699) (lf 129749620490296) (lf 63228026183699) (lf 63228026183699)) (lf 3490077) (lf 8855446045267516456984)) (node (node (lf 352293) (lf 1004421477716131914) (lf 352293) (lf 352293)) (lf 123709958095064) (lf 3309923) (lf 9150593959243499175976)))) (node (node (node (node (lf 89070240874630) (lf 9150512897748741242926) (lf 89070240874630) (lf 89070240874630)) (node (lf 1433647) (lf 1004423677678944344) (lf 1433647) (lf 1433647)) (lf 7315693605) (lf 3187075)) (node (node (lf 720655664502898824) (lf 123159664394326) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023607) (lf 765688909446594572) (lf 66524816023607) (lf 66524816023607)) (lf 68727597867109) (lf 8264843985735028801552)) (node (node (lf 15944730714125) (lf 122604942393356) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503909063) (lf 8707709969688055742500) (lf 15503909063) (lf 15503909063)) (lf 115457138689183988937637950) (lf 8855139800492854706200)) (node (node (lf 100617059377319) (lf 1004411579963850794) (lf 100617059377319) (lf 100617059377319)) (lf 66526963769369) (lf 3277113) (lf 8855301932278463594524))) (node (node (node (lf 1122313) (lf 8043645207327418089526) (lf 1122313) (lf 1122313)) (node (lf 4362461201) (lf 7305541231908302716936) (lf 4362461201) (lf 4362461201)) (lf 7315742795) (lf 864780748316999696)) (node (node (lf 14161240211) (lf 9150666042126304673878) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 8707709956493916209164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16577781943) (lf 95667175669776)) (node (node (lf 86441664369572614215221262) (lf 1004413777510744084) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663117) (lf 891806189405798442) (lf 1663117) (lf 1663117)) (lf 8657969249) (lf 8855220865286147522584)) (node (node (lf 57728185999399) (lf 122609640030264) (lf 57728185999399) (lf 57728185999399)) (lf 1810525) (lf 3342663) (lf 95668786282536))) (node (node (node (lf 5033517067) (lf 123157785346106) (lf 5033517067) (lf 5033517067)) (node (lf 16308953267) (lf 8117414143935113560072) (lf 16308953267) (lf 16308953267)) (lf 7584211023) (lf 864793393975787578)) (node (node (lf 12282175639) (lf 1004400582565707784) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187741) (lf 7305757411287486660628) (lf 106115557187741) (lf 106115557187741)) (lf 2056315) (lf 7600923328666862616592)) (node (node (lf 2214830105) (lf 1004411579561197604) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998050958) (lf 8707709977384637136946) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3244301) (lf 8855364980474223640600)) (node (node (lf 11342758024) (lf 1004413780866187334) (lf 11342758024) (lf 11342758024)) (lf 778319) (lf 3277149) (lf 9298023796645367906344))) (node (node (node (lf 9731956875) (lf 9298276011418640646208) (lf 9731956875) (lf 9731956875)) (node (lf 103366039732372) (lf 738667308461096972) (lf 103366039732372) (lf 103366039732372)) (lf 16175186156) (lf 6715299469142098378768)) (node (node (lf 972865490711134356) (lf 1099000913752653832) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564847) (lf 7453250307880231714852) (lf 1564847) (lf 1564847)) (lf 68727329366077) (lf 138548129792016)) (node (node (lf 8265006124671490523280) (lf 122606687027238) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 133055538446547) (lf 8707755018878469062716) (lf 133055538446547) (lf 133055538446547)) (lf 3178789) (lf 9298275989428408090648)) (node (node (lf 4093992997) (lf 1062960575552520266) (lf 4093992997) (lf 4093992997)) (lf 843877) (lf 3228009) (lf 7084369475098456277038))))) (node (node (node (node (node (lf 155653) (lf 8264979110216524578862) (lf 155653) (lf 155653)) (node (lf 7315218445) (lf 122610311200848) (lf 7315218445) (lf 7315218445)) (lf 1925351) (lf 3285391)) (node (node (lf 13892706443) (lf 136353267253326) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 7748371178268217606156) (lf 31339772698647) (lf 31339772698647)) (lf 7852679219) (lf 7895891089861657165840)) (node (node (lf 3959660571) (lf 1004393985764278284) (lf 3959660571) (lf 3959660571)) (node (lf 106115624304800) (lf 9002776810074652622884) (lf 106115624304800) (lf 106115624304800)) (lf 139105067180221) (lf 8855446040869469945872)) (node (node (lf 1368227) (lf 122606687223846) (lf 1368227) (lf 1368227)) (node (lf 48934106587207) (lf 990895279094595644) (lf 48934106587207) (lf 48934106587207)) (lf 3309863) (lf 6715398554930970476572))) (node (node (node (lf 2483200005) (lf 136351119769646) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 1062972122370768988) (lf 131403384971431) (lf 131403384971431)) (lf 6912794663) (lf 3539325)) (node (node (lf 87970662154376) (lf 136354072559706) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023593) (lf 76971183112204) (lf 66524816023593) (lf 66524816023593)) (lf 16980549875) (lf 6715371526736136437776)) (node (node (lf 85837127663781805736280076) (lf 122604942589964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1777801) (lf 8707809048879858073636) (lf 1777801) (lf 1777801)) (lf 2023647) (lf 7084306412609045069848)) (node (node (lf 100617059360903) (lf 1062954526829281322) (lf 100617059360903) (lf 100617059360903)) (lf 1794139) (lf 3506491) (lf 123155772080156))) (node (node (node (lf 9740061028098951421956) (lf 131953610063926) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 925737) (lf 6125057697579801018376) (lf 925737) (lf 925737)) (lf 16846250155) (lf 1080943082922860560)) (node (node (lf 10182728842672787832836) (lf 9298240000213807661152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 8707836057283482812428) (lf 1548349) (lf 1548349)) (lf 66528306077753) (lf 6863008529720864587792)) (node (node (lf 1826977) (lf 122605479460884) (lf 1826977) (lf 1826977)) (node (lf 1810573) (lf 7453331375972059414570) (lf 1810573) (lf 1810573)) (lf 3219847) (lf 8855256894083166552088)) (node (node (lf 31338833158153) (lf 129755190755384) (lf 31338833158153) (lf 31338833158153)) (lf 1567320846489067548) (lf 3293515) (lf 8855256902879259574312))) (node (node (node (lf 11476885643) (lf 8855365002464456196160) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 1062924286098538504) (lf 133603213631667) (lf 133603213631667)) (lf 16040943791) (lf 1080969474624847936)) (node (node (lf 7896026202252887867526) (lf 909832137216704520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980123837) (lf 81370840432660) (lf 16980123837) (lf 16980123837)) (lf 8255135803) (lf 113259361976336)) (node (node (lf 6509830169) (lf 1004421475165995044) (lf 6509830169) (lf 6509830169)) (node (lf 62127843434513) (lf 990895278289027128) (lf 62127843434513) (lf 62127843434513)) (lf 3277077) (lf 136349643374616)) (node (node (lf 129205167055019) (lf 108864469794886) (lf 129205167055019) (lf 129205167055019)) (lf 1843297) (lf 3473761) (lf 131952670539816)))) (node (node (node (node (lf 155655) (lf 105564793733166) (lf 155655) (lf 155655)) (node (lf 499725) (lf 129757338239056) (lf 499725) (lf 499725)) (lf 1925283) (lf 3178869)) (node (node (lf 1140957193) (lf 8855419053356566134862) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 8707601870102859120652) (lf 855784546461073558) (lf 855784546461073558)) (lf 16846332147) (lf 9297843639466133225488)) (node (node (lf 12550643867) (lf 122604942196748) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 7305757420083579682852) (lf 680003) (lf 680003)) (lf 139104664395965) (lf 9298239956233342550032)) (node (node (lf 10773348921001831055364) (lf 105014501376038) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8191327264458147414166) (lf 9003074060844199149628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162419) (lf 8264925057125391384604))) (node (node (node (lf 4765048839) (lf 9298167915131978907694) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 134155384815720) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1108016365720617126) (lf 3506559)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242289688) (lf 1098955282677432332) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 8121147447) (lf 8264898028930557345808)) (node (node (lf 88521223348365) (lf 1004392886789505044) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175256455500754599946) (lf 9003074047650059616292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1126035162746568894) (lf 8855193843688383250456)) (node (node (lf 8486322024707295297670) (lf 1004423675128807474) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 67626206978123) (lf 3506497) (lf 8855446047466539712540))) (node (node (node (lf 92919001391241) (lf 9298239977124063477814) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583637521) (lf 8707601867903835865096) (lf 7583637521) (lf 7583637521)) (lf 8389533805) (lf 864780749122306076)) (node (node (lf 85772108734610) (lf 1004379691844468744) (lf 85772108734610) (lf 85772108734610)) (node (lf 8389107771) (lf 6272631656766815633428) (lf 8389107771) (lf 8389107771)) (lf 113643749955258445950812216) (lf 8855256889685120040976)) (node (node (lf 1237135) (lf 1004393987374891044) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 8707709972986590625834) (lf 44535523139655) (lf 44535523139655)) (lf 3350935) (lf 9150422813661565763608)) (node (node (lf 7046897705) (lf 1004413780195098684) (lf 7046897705) (lf 7046897705)) (lf 15101304989) (lf 3178833) (lf 7600923341861002149928))) (node (node (node (lf 9887580933094851559428) (lf 136352327729216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12013838485) (lf 7305577262904345001996) (lf 12013838485) (lf 12013838485)) (lf 62129722695761) (lf 1080977171206242382)) (node (node (lf 48932092846101) (lf 1004418174752014344) (lf 48932092846101) (lf 48932092846101)) (node (lf 532543) (lf 6936723459416915230756) (lf 532543) (lf 532543)) (lf 16980598971) (lf 9150512881256066826256)) (node (node (lf 12953329821) (lf 1062954526426628132) (lf 12953329821) (lf 12953329821)) (node (lf 1513271053890756624) (lf 1062958370958917688) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 3424537) (lf 8855419023669752184856)) (node (node (lf 1053937981793255562) (lf 1099000917913403462) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 106390194929471084095537184) (lf 3162467) (lf 9150548923247225389096)))) (node (node (node (node (lf 1204359) (lf 9298023799943902789678) (lf 1204359) (lf 1204359)) (node (lf 7315365925) (lf 122609640210514) (lf 7315365925) (lf 7315365925)) (lf 7852597349) (lf 3424633)) (node (node (lf 82209907356971112272592904) (lf 9150666037728258162766) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 6936741460621285212172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16309182643) (lf 7084252365015470014480)) (node (node (lf 14698111115) (lf 909832137485139980) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 7969840206738331500580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1139548161054572732) (lf 85772107743256)) (node (node (lf 88859811120685952419553314) (lf 1099000915765919782) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 66526963769431) (lf 3424567) (lf 8855256896282189807644))) (node (node (node (lf 13355835527) (lf 8855274924974350483510) (lf 13355835527) (lf 13355835527)) (node (lf 532527) (lf 6567671468958578475016) (lf 532527) (lf 532527)) (lf 13282196226605860044840) (lf 837748699420712976)) (node (node (lf 12013723795) (lf 9150566962934502342742) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 7969840193544191967244) (lf 103916399648939) (lf 103916399648939)) (lf 16712130743) (lf 6715398548333900709904)) (node (node (lf 8117288054694580748428) (lf 1004400583371014164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053962173398212746) (lf 8707709970787567370278) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8658034801) (lf 7600842268271616311320)) (node (node (lf 3825541159) (lf 122608834625592) (lf 3825541159) (lf 3825541159)) (lf 9224371956933029675162) (lf 3211591) (lf 6862972514117985091624))) (node (node (node (lf 756688309946753158) (lf 9298023806540972556346) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11289920813158002606098) (lf 74773770469384) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16980517101) (lf 1080956280485314600)) (node (node (lf 5838921751) (lf 860278797419986952) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 846758097833099284) (lf 68723839311901) (lf 68723839311901)) (lf 136905708437720) (lf 8264979093723850162192)) (node (node (lf 1826959) (lf 860290893927120932) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 8707836073776157229098) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3260681) (lf 8855301930079440338968)) (node (node (lf 92919873962120) (lf 122608163815484) (lf 92919873962120) (lf 92919873962120)) (lf 794719) (lf 3342673) (lf 8265006128515753967656))) (node (node (node (lf 5301739535) (lf 8855446067257749012544) (lf 5301739535) (lf 5301739535)) (node (lf 16443220133) (lf 8707529812508821061644) (lf 16443220133) (lf 16443220133)) (lf 111225898279995991999184976) (lf 5756068777307456864272)) (node (node (lf 119307280490633) (lf 122604674154504) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581247) (lf 765702100364902436) (lf 1581247) (lf 1581247)) (lf 16846250171) (lf 123154966773776)) (node (node (lf 12953329809) (lf 860285396503117862) (lf 12953329809) (lf 12953329809)) (node (lf 133605361377491) (lf 1062968266563715128) (lf 133605361377491) (lf 133605361377491)) (lf 3522845) (lf 9150593950447406153752)) (node (node (lf 499755) (lf 1004423676739420234) (lf 499755) (lf 499755)) (lf 1013431976714764448) (lf 3342691) (lf 9150666016837537234984)))) (node (node (node (node (lf 872488965) (lf 9298086850338686091310) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 122610042863704) (lf 3154468903) (lf 3154468903)) (lf 7852564517) (lf 3219847)) (node (node (lf 720655664502898824) (lf 131955757547606) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772715033) (lf 8707628891700623392780) (lf 31339772715033) (lf 31339772715033)) (lf 1675405039932162148) (lf 8855139796094808195088)) (node (node (lf 33537050976269) (lf 1004418175020449804) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442438) (lf 8707755005684329529380) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2056439) (lf 9150287705672744402968)) (node (node (lf 96218610196615) (lf 909832139498405930) (lf 96218610196615) (lf 96218610196615)) (lf 15101272279) (lf 3309881) (lf 9150449837458353291292))) (node (node (node (lf 9739988966106397196292) (lf 8855301946572114755638) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7583834159) (lf 7453115184498247565320) (lf 7583834159) (lf 7583834159)) (lf 7181262891) (lf 927831143100301328)) (node (node (lf 14161436819) (lf 8855446081551400173658) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 891789697402585100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577650871) (lf 8264925050528321617936)) (node (node (lf 1319067) (lf 122605479264276) (lf 1319067) (lf 1319067)) (node (lf 15906611403) (lf 909820588183715882) (lf 15906611403) (lf 15906611403)) (lf 8657838145) (lf 9150368770466037219352)) (node (node (lf 57727112241161) (lf 118760074313784) (lf 57727112241161) (lf 57727112241161)) (lf 68725987057755) (lf 3162443) (lf 8264925063722461151272))) (node (node (node (lf 9597722763) (lf 8855446063959214129210) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 846751503716155400) (lf 12550824083) (lf 12550824083)) (lf 16175194347) (lf 1080966176089964602)) (node (node (lf 12282159251) (lf 122604673761288) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 7453331363877431509012) (lf 139101174472891) (lf 139101174472891)) (lf 8389615731) (lf 105562780467216)) (node (node (lf 2214830097) (lf 909832139095752740) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998018190) (lf 891816085010481208) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3326221) (lf 117657945423896)) (node (node (lf 11342741640) (lf 122608834707526) (lf 11342741640) (lf 11342741640)) (lf 1843423) (lf 3318163) (lf 113260972589096))) (node (node (node (lf 9731956871) (lf 117661569302606) (lf 9731956871) (lf 9731956871)) (node (lf 134153036513444) (lf 6936714439023520940044) (lf 134153036513444) (lf 134153036513444)) (lf 1974510) (lf 6862873421732043227152)) (node (node (lf 972865490711134344) (lf 1004384090159480844) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1581121) (lf 765702101975515172) (lf 1581121) (lf 1581121)) (lf 68727329235005) (lf 8265105194513416765456)) (node (node (lf 303139) (lf 860290894061338662) (lf 303139) (lf 303139)) (node (lf 119861130453138) (lf 8707773033276978577468) (lf 119861130453138) (lf 119861130453138)) (lf 3195173) (lf 6420223628153316507676)) (node (node (lf 2885984269) (lf 1062972121162809418) (lf 2885984269) (lf 2885984269)) (lf 876645) (lf 3260777) (lf 8264961095818015064110))))) (node (node (node (node (node (lf 286725) (lf 8855274920576303972398) (lf 286725) (lf 286725)) (node (lf 499749) (lf 12818645072) (lf 499749) (lf 499749)) (lf 1990887) (lf 3457393)) (node (node (lf 11745222791) (lf 138552290541646) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 7969732107153134878732) (lf 65424633258023) (lf 65424633258023)) (lf 8255332403) (lf 8264825971336519286800)) (node (node (lf 6107144219) (lf 860280996711710732) (lf 6107144219) (lf 6107144219)) (node (lf 12953567392) (lf 846766893926121508) (lf 12953567392) (lf 12953567392)) (lf 139105067049149) (lf 9150593946049359642640)) (node (node (lf 1400995) (lf 1004418176765280294) (lf 1400995) (lf 1400995)) (node (lf 65426781003847) (lf 8707854098070271393852) (lf 65426781003847) (lf 65426781003847)) (lf 3326247) (lf 7084333436405832597532))) (node (node (node (lf 1105927) (lf 138550143057966) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 1099000919389798492) (lf 131403384971407) (lf 131403384971407)) (lf 16040911015) (lf 3359103)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 972854491232010252) (lf 66524816023577) (lf 66524816023577)) (lf 16980582645) (lf 6862945479326081286160)) (node (node (lf 85837127663781805736230924) (lf 1062954524816015372) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14497136776) (lf 8707836070477622345764) (lf 14497136776) (lf 14497136776)) (lf 2023615) (lf 92369177608216)) (node (node (lf 6715398561535624495238) (lf 1004411580500721714) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 51133398278219) (lf 3522875) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 136351656640566) (lf 92918464454791) (lf 92918464454791)) (node (lf 532497) (lf 738665109437841416) (lf 532497) (lf 532497)) (lf 15772246187) (lf 10939990040)) (node (node (lf 1243006692703223812) (lf 9298276037806919712880) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362575931) (lf 1062926485121990668) (lf 4362575931) (lf 4362575931)) (lf 66528305946681) (lf 7084369458605781860368)) (node (node (lf 1269911) (lf 1062972117538930708) (lf 1269911) (lf 1269911)) (node (lf 1941645) (lf 846770193803214890) (lf 1941645) (lf 1941645)) (lf 3227907) (lf 9150404799263056248856)) (node (node (lf 57728185999397) (lf 129757338239032) (lf 57728185999397) (lf 57728185999397)) (lf 15101305051) (lf 3359055) (lf 9150404808059149271080))) (node (node (node (lf 13624500363) (lf 119859653066816) (lf 13624500363) (lf 13624500363)) (node (lf 12685041829) (lf 1062924286098735112) (lf 12685041829) (lf 12685041829)) (lf 16040911023) (lf 1135012670153392192)) (node (node (lf 1253401) (lf 1004413776705437704) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 1062930883168305172) (lf 139101174472861) (lf 139101174472861)) (lf 16980599027) (lf 8043708236831480463376)) (node (node (lf 6509830161) (lf 1004423674189283364) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192721) (lf 103361072824376) (lf 62128917192721) (lf 62128917192721)) (lf 3293461) (lf 138548666662936)) (node (node (lf 129204361715851) (lf 122608834904134) (lf 129204361715851) (lf 129204361715851)) (lf 53332555800657) (lf 3490145) (lf 136350717116456)))) (node (node (node (node (lf 155659) (lf 8265006131814288850990) (lf 155659) (lf 155659)) (node (lf 892989) (lf 134155384815696) (lf 892989) (lf 892989)) (lf 1990819) (lf 3277173)) (node (node (lf 44531361882121) (lf 9298140911126400680014) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 9002749775282748817420) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16443662547) (lf 6198808649475800924176)) (node (node (lf 12550627475) (lf 1004406080392364044) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 7453331372673524531236) (lf 1630279) (lf 1630279)) (lf 139104127525053) (lf 9298275985030361579536)) (node (node (lf 11275640994) (lf 1062954526560845862) (lf 11275640994) (lf 11275640994)) (node (lf 9076798002144061571222) (lf 1099008059235991656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309875) (lf 8855220867485170778140))) (node (node (node (lf 11208302727) (lf 9150666020136072118318) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1099008066416705644) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 13282196226605860044900) (lf 3539327)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 7305757406889440149516) (lf 1531963) (lf 1531963)) (lf 7986667575) (lf 8855193839290336739344)) (node (node (lf 103914386137229) (lf 860278798225293332) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328513094792527882) (lf 6936741474914936373286) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8658067577) (lf 9150341748868272947224)) (node (node (lf 1384489) (lf 122607492726834) (lf 1384489) (lf 1384489)) (lf 51133398212635) (lf 3522881) (lf 9150666010240467468316))) (node (node (node (lf 10268844169) (lf 105565599039546) (lf 10268844169) (lf 10268844169)) (node (lf 7583834129) (lf 747672311913824264) (lf 7583834129) (lf 7583834129)) (lf 13429788193594314408036) (lf 1080953531236483100)) (node (node (lf 1237015) (lf 1004384089891045384) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 6936714443421567451156) (lf 68723570860061) (lf 68723570860061)) (lf 113643749955258445145505848) (lf 9150404794865009737744)) (node (node (lf 1564823) (lf 860280998322323492) (lf 1564823) (lf 1564823)) (node (lf 61028331806791) (lf 891806191687614506) (lf 61028331806791) (lf 61028331806791)) (lf 3178761) (lf 105563317338136)) (node (node (lf 7046766601) (lf 122608163618876) (lf 7046766601) (lf 7046766601)) (lf 16980353181) (lf 3244369) (lf 105564391079976))) (node (node (node (lf 9731940491) (lf 138551351017536) (lf 9731940491) (lf 9731940491)) (node (lf 16443138213) (lf 7453151215494289850380) (lf 16443138213) (lf 16443138213)) (lf 7584194665) (lf 1080981569252753494)) (node (node (lf 48932092846089) (lf 1004421473286946824) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 747687703466000420) (lf 516155) (lf 516155)) (lf 16846315739) (lf 9298086833846011674640)) (node (node (lf 15100813469) (lf 1062972118612672548) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 1062960569982206008) (lf 1728595) (lf 1728595)) (lf 3490073) (lf 9150566928849641881624)) (node (node (lf 1053944578863022218) (lf 122609103142986) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 106390194929471084095471648) (lf 3195235) (lf 8855419032465845207080)))) (node (node (node (node (lf 1204363) (lf 8265069182209072152622) (lf 1204363) (lf 1204363)) (node (lf 7315169293) (lf 1062972121699680338) (lf 7315169293) (lf 7315169293)) (lf 7047258149) (lf 3449251)) (node (node (lf 79724190736521) (lf 9298239990318203011150) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 7305676342096147333132) (lf 35737953558569) (lf 35737953558569)) (lf 9224480056519836713138) (lf 7600761199080276983824)) (node (node (lf 14698373275) (lf 1004413776973873164) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 8117414159328276348964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1139548160517701820) (lf 8043483061248158040088)) (node (node (lf 88859811084653856798556166) (lf 1004406082405629994) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332287348761) (lf 3506487) (lf 9150422815860589019164))) (node (node (node (lf 11208417415) (lf 9150422830154240180278) (lf 11208417415) (lf 11208417415)) (node (lf 385041) (lf 630578718380752904) (lf 385041) (lf 385041)) (lf 13282196226605860028456) (lf 837759150552727568)) (node (node (lf 14161207443) (lf 8855446079352376918102) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 8117414146134136815628) (lf 103916399583387) (lf 103916399583387)) (lf 16577880279) (lf 6862972500923845558288)) (node (node (lf 8117414157133615939732) (lf 1004406080929234964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1810635) (lf 91266445082662) (lf 1810635) (lf 1810635)) (lf 8658034785) (lf 95667712540696)) (node (node (lf 2751782921) (lf 122609103093816) (lf 2751782921) (lf 2751782921)) (lf 9224371956933029609626) (lf 3227975) (lf 7084333443002902364200))) (node (node (node (lf 2885787659) (lf 8855364999165921312826) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 1062924286098341896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 138554573168874) (lf 864791194952532022)) (node (node (lf 10268893331) (lf 1004393985495842824) (lf 10268893331) (lf 10268893331)) (node (lf 8389107741) (lf 1062930883168108564) (lf 8389107741) (lf 8389107741)) (lf 16712122584) (lf 8855274904083629555728)) (node (node (lf 8191210140627507527822) (lf 1004406082002976804) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 1062942977796407338) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3293449) (lf 9150449835259330035736)) (node (node (lf 11342758052) (lf 1062972120223285308) (lf 11342758052) (lf 11342758052)) (lf 778331) (lf 3359063) (lf 8855301938875533361192))) (node (node (node (lf 3154239499) (lf 9150666030031676768320) (lf 3154239499) (lf 3154239499)) (node (lf 16443220117) (lf 9002677717688710758412) (lf 16443220117) (lf 16443220117)) (lf 16175186156) (lf 6198790635077291409424)) (node (node (lf 720660063086346376) (lf 1062954524547579912) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564859) (lf 6936741473815424745508) (lf 1564859) (lf 1564859)) (lf 16846119099) (lf 131951059927056)) (node (node (lf 15100813457) (lf 1004400584578973734) (lf 15100813457) (lf 15100813457)) (node (lf 120410953375891) (lf 129749620686904) (lf 120410953375891) (lf 120410953375891)) (lf 3359007) (lf 9298167903037351002136)) (node (node (lf 352269) (lf 111063493050442) (lf 352269) (lf 352269)) (lf 123709958095008) (lf 3178857) (lf 9298239969427482083368)))) (node (node (node (node (lf 1409359877) (lf 119858445107246) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 1062972122102333528) (lf 61026049810471) (lf 61026049810471)) (lf 1892455) (lf 3375485)) (node (node (lf 79724123619464) (lf 136353804124246) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279136297) (lf 846753699786588172) (lf 66524279136297) (lf 66524279136297)) (lf 1675407238955417700) (lf 9150287701274697891856)) (node (node (lf 51129237020685) (lf 1004421473555382284) (lf 51129237020685) (lf 51129237020685)) (node (lf 1777863) (lf 8707773020082839044132) (lf 1777863) (lf 1777863)) (lf 2056431) (lf 9297861658262689251352)) (node (node (lf 127005338443943) (lf 105014769614890) (lf 127005338443943) (lf 127005338443943)) (lf 16711950553) (lf 3326265) (lf 113260167282716))) (node (node (node (lf 9740061023700435124228) (lf 9150449851752004452406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583686673) (lf 630578721601978376) (lf 7583686673) (lf 7583686673)) (lf 16040960235) (lf 1008895936393117712)) (node (node (lf 7748434236364146507923) (lf 9150593986731289870426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 76972793921548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9150697582724241866934) (lf 8855220860888101011472)) (node (node (lf 1319063) (lf 1004418175557320724) (lf 1319063) (lf 1319063)) (node (lf 14832722061) (lf 93463857528874) (lf 14832722061) (lf 14832722061)) (lf 3162371) (lf 9297942723055982067736)) (node (node (lf 3825541157) (lf 122610042732600) (lf 3825541157) (lf 3825541157)) (lf 53332555816989) (lf 3195211) (lf 8855220874082240544808))) (node (node (node (lf 11476770955) (lf 9150666026733141884986) (lf 11476770955) (lf 11476770955)) (node (lf 16308986035) (lf 8707709954294892953608) (lf 16308986035) (lf 16308986035)) (lf 16175194343) (lf 12886237248)) (node (node (lf 14429642899) (lf 1004406080123928584) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 846758099175309332) (lf 12685107357) (lf 12685107357)) (lf 8389615723) (lf 8855301925681393827856)) (node (node (lf 6509830173) (lf 1004413778584485924) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 909830483788398648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3457297) (lf 119856968712216)) (node (node (lf 1400875) (lf 1004418178912763974) (lf 1400875) (lf 1400875)) (lf 1827035) (lf 3375457) (lf 8855364989270316662824))) (node (node (node (lf 11745239183) (lf 119860592590926) (lf 11745239183) (lf 11745239183)) (node (lf 134152365310100) (lf 7305649320498383061004) (lf 134152365310100) (lf 134152365310100)) (lf 1974508) (lf 7084234350616960499728)) (node (node (lf 1269787) (lf 860277698176778252) (lf 1269787) (lf 1269787)) (node (lf 4362575929) (lf 7969759141945038684196) (lf 4362575929) (lf 4362575929)) (lf 68726792364093) (lf 9150548910053085855760)) (node (node (lf 319523) (lf 1004406082137194534) (lf 319523) (lf 319523)) (node (lf 133055269986450) (lf 103361072988220) (lf 133055269986450) (lf 133055269986450)) (lf 3260709) (lf 7084306414808068325404)) (node (node (lf 7315218469) (lf 1099000918181838922) (lf 7315218469) (lf 7315218469)) (lf 942183) (lf 3309929) (lf 8855256906177794457646))))))
set_option maxRecDepth 524288 in
private def p17632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3a085c1090216006a60cc19103b530260878156859f0b3c6044c17896e14b260ac433182715142be4c118b5a303e2f383f0981b0f0c29883ee98170414604c4e30565301e22081ea980b01c45fc4beb87e22fac0794c0387962b52600c229045e11940f7474188aa11fa180c3010e8203ca5ffc4f707712ff606d829097f7045c1db46258aea18925fcc051013d2fde0278be68c5b18b41f74bf587960fda5f9c14901392fc603880a0879b05bc1e64be180fe08b25d8c57102492eae5db83ee972304140924ad98ae6049256ac17707ed1d062b785ac8c5f11a4116462d8a0218ae30785e082f30bd40bc43cd879a0fda314c5f10bbd189e2a585de8c4705b45dc417382e62ee209dc13b0be5100e30284028c430f0c1f6461b88c608aa30bc2b30b4f169c2f5461387aa2eaa304c18517c117e60c38ad4893f106424f429f84821d0214bc29f052d14ce17685328bd3050c56c45dd861217e22e5c17d17610fbe1ea83ee86270c24189428b85e20a2a0ccc17f033106560bf8194832f05fc0cb432f86160cba110c2f3044106360be818c84af060412b45b185da2e42180c2ed06010c56184831486ab0f6c1aa45af8b6216ba2d3c5b10b4d04ee2f4813a8ae717a42b945a98bd2172a2b7c5e90add00462d480108b1716a42c5455d8b5215722acc5a90ab116462d485908ba717742e946078c12181a2e4c6090b91176630b85d88c1f188c31045a38c46168a2f8c6290be1152e314854a8baf18a42eb45c78c52171a2d0c6290b41164e31485928c0b181430745db8c0a176a2cdc6050b35173e30985ce8b83184c2e0455b8c26156a2f6c61b0bd914fe30d853e8a3718bc28d45f58c56146a2f9c62d0a3517c6313851a880717c420145ef8bde100a2f6c5ed080515e62fa84028aef17cc201413b8af204ea2a5c577027500462a580108a8f151c00845438a86004229fc53f00210ace17782b287170f641c5435787b60d5a196c30b06590cc6185833087db0f541f6479d82d21e7230ac1d3031d0c1e17b861482f305e41834bdd830a2f723e3c1870f8d2f5617b8bd4978f05d45e340bd892a02f218bc309062d290617d8a4084570bec115423185f608c21afc3e306bd07a60c381e883db061c0f641eb830e07aa1d8c3df07610d661f1835886bb0f8c1ae428f85f20a3a149c2f905250a5617c829485870bdc16142bd85ee0af215dc2f7057506ae0c281aa835306140d441ad830a06b20f7c18703dd069e0c281a687230f841c8438f87c20e3a146c2f905190a4617c829097430bdc5d041f1830e07c21c6c3e107190c0e17a830287730f7c1dc43b587be0ed21d9c3df07650ede1ef83b687eb0f741fa43f387ba0fca1fbc3dd07ed2f3e0c38bce85cf05b417340e385f2038a5f7c46308f92fb60788beb8bc615b630b856c8b2b185c2ca4be980fe2f9e0b880a297cb05cc18246118ace18425f1c42909a51146228841097af00e4215831c8f87021c041801a8f3b0f5429e83ec8e83090c12286de8aeb16c42ba472382e203da30ac4ed05790fc61ea83f08553117c22e8410854b185c30a429f853e0a94392829b0e450a9615382a10f850a7e154829f054a1d02151c51d0a210a5e15182968f2f2f5c3ce82c70f2d20fe3ab82c70e991f1e2238410857f0bdc15f42a3907e0a8c14c87c6907f1f6414e883e8e8f05140a880f6852f1d1c39782970ead2f865ec8bdc97bf0f841ee83a297bb00bc0d54bdb87be0f841bd4bd98852109c2964255830209525ebc2cb05a2214a5eac4ed057d2f4e2ff85578bba155a160c2f705812f4617b84ed05812f3e223806703dd08be17d822e973f0bd45cf4bcd979a2a540fc8aba979b083c0fa8a9c973308345cc423d8d461aa411e86ae9797119c23284109793147426b45678bba159a2b4c5a90ad12f1e03f80a085cf0b9c18245338a660c025e2c17506092f0e273852c97770f8c1f0831c8b1b05dc5dd40a58c36163204fc0a50282027a05ec0bd07010a261788288806b00d4044831c9783006c08481568b1318a42c44bbf8286054c04e45718bc213a6311857089cf13a42738410977b05d45ddc07f0145063e0c1818e97730bd4183435b87c602241ad4bb78b5a179e2f485e6976b02bc00d4bb380fe05d404d4bb1882e063218bc425005a0c5a30ec57d0aa318742a84baf88c611ea24fc4f9093d04a60398129025a055a301c6130c052eb6237843081c712f407182909757057c09d83ed0aee18a42ef4ba98afe1596302856495b3050409f822f0a460a4a56ac44108212906231822e8b8b17141058209148117165188211149916f602f807287f30f741fc400795aa09d456c4005800e00142de40af815e02b40ab45839752160a1adc46906b508b617d822c8013002400185c48b7b121412a458787c60d6a2a6c54d0b0d16e62ee85b88b67186c2de45418a8216ca5d4c61b0bed2e9e2da85be8b3f15342cf4ba5801200042fcc421062915162a285f88b6b15142da45c588760cba114c2fb045115262a485c49747186c2c1455f8c12157a06cc0e101ba006a06bc0d901ae006a182c2f506092e8616d8b9f82da0c1230fc5a10c52187a023c04700352e76105820903e62a725cdcb2704222a1a596cb2d04222a3a5ccc21103ee2d325cbc47308e22dda5cac47108e62e225c9c033006e055a5c8c1690601) (ReplayFast.packedGroup 6 0xe00188e50351000e0d480050006054c0a1835e80130d340048ba71749001602b8001000a18444b4895900b62342001c1a900ae000c002861105f20bec629802f129606bc0d6896912b2107c19d896112ba10ec1a688e1065e17042fd41a980ae07c440c805703e206a44b641f1800a252c1ae874d000a252c308852b06722efc23e823d11e607c4465423d800a184400e823c8e9b249c00e88f686bb000c002861106760d1c50589fb145227a41a68ba50b6e1704197843d12e6269202bc05706ba2064002894b0a56054c0a1834708ee282c0518a2911ee11cc049874c90330d1c4b6435d80ae00140a9814306ba252c1afc0a306bd0d76295844b08f2015c002861102a60bec17a896912b211bc19d835d12c225741a68819046a21921afc005129623fc1af833b13ed23fe295844b08f211bc3a682fb05ea23a611b824710211d3617d82f50e7b1b7c11a86be86bf14ac002861102a60ca41af844b08f227944798a0708e20d3404986ea80af015c39e874d11d228a4108892291d300144a581af11ca14ac23c81530286026c002861113d223dc4e28927084200ac046803f0ab218044748473141523a617c82f5086a1b7c14d86cc91cb00140fc821112e6241a470c4131759236621084308e9b1cf447f896d0e9a08144a7474d92e6001239ec0050e9a1cf4468c973129d1cf600286110a56054c0a1894b180e026c4d088d91332241c046833906ba267c23e873d13391d360d48339000a252c0a981430136001430881f7119608f648c80930e9907c60a9852b06ba238447488e508e602441a686ea83530014308852b02a6050c4b4895911fe0ce41ae896112ba0d340d3c47d014211cc04886ea80af001430882f705f20bec0d381a9004e004c20281f1031e25a44ac894f00b623fc02b823d067225844ae834d087a25f211ec2f705f6001417c81a9080a069c00981f1031e253c01389690c222564629805b11a225a42958153028625d404d84790479016e19d834712c225744b6843b069a016c4bec5dd174e0cba11ec2fb05ea073c11e4979800a25cc10481f3120e0d1c4d24975811a23fa4b9c2f705f20bec293c1eb0a4e07a24a5c1d318a524be0158040922b009407481c507f1244601580e900812356223806703e1172e01085ca917f303c2cb4853873622ca41fc417182a172a41bc397117d1bf61cc839b0df91bfe37f868b072e1c1a33dc67b053619fa3cbc4890bd91d36295847d02a60d744918911122a1cf61a684730dd5184617c82fb007310ac01c81ac8c1b00940748ba88a4f101400981ac8663016c21e83308403130c24e4005800a252c10080051296240c6038c54840307cc4b9414f90ee0a8441e40058402240c4b9897905ee0be429382f5131a0014497827904da09cc4c984d312ea25f42628797056220dc0658853053220fa002c9791306001413a82ff12f900164c180c1131a0804481897312f2053c17b81430a4e0bec4c984d3082a13140c7800511aa03dc074873d03c21d32002c97905f60bfc4be826712ea1214308849d0c1a02940028299046a091c360804d0e79260e4c68201120625cc4bc852b0a4e0bd40fa897d04ea260c23e899309a611cc2628876931f1b8411b881292070bdc17d8c58840325e417b852705f60bd4481820104ea264c62d898d09a61314429881303c225cc6038211131d316e4c68903040209cc497802304ea264c133897512f210543084201920625f410c8201131e25cc603c2f705f6301a308c4850152184412a858f014a159c30680c7054e1272308c29b0532031c308849c98b3017c0f44ba9818e2ea42e54c5780a603f262ac98f042e240a629c2f905f600bc0d34a5587322952628c2ef09c617c2627c187030a08aa280c4e30a01309e0b38075184e0fc2626c07102d604e22afc021038a10741fcc041076b18740c6415d822e13dc1da411b82ee0fe204ac15d0bbe17942a5855f02360252605c2d703c2302a625c3c30249295606984ab0715291e52381cf03822c22523ca550386291a2d3c5a707d931260ba8bb8988f036400d825905212ed602f818717692ec60af8107077e2ec41f642b382be0aca5f5c2a117d5185e27181050c2d0a2e15080d1095a0a2a622c21104162a2a621c211041629ea620caab04122c2a5c7cb2b04122b1a5bbcc4116ee131c5c74c418986132c5bc4c3f8732226a61ecbcf030e0ee40328b9b8222006a562cb9b04160824562471f877a1c7a61dc16501e530e625584cc97d703445f540bb821204ca05bc0bb016e055a3e5c7cb0fee302c3c14beb8a6e05941cd8bea986f04341604c35910a0d8c37c48939126230c38583631129224e61a836706ca224a61ac70706c21bb2619c46901120d7260fc0d5183d30c602f8c1c985f01440514c1d888207b25fdc1ed00c6017c05043338666045c5fd82c08567041427283bf0566307409241a5810e0694117462787aa0e5c069862707e130b60148198984311a46104c2b8452053414a4c29888a07ba270c4e10a01309e1aa85c98b921792612c19d180118b6298862c98471f0c1174c21811208ba60fc4af051118be1ad8bcf0c5d0cce1998115076d18963128124983b15cc2d245ef8a8a17ba317c0890c5d306601d8c188c5718ac1f64c1b8292028a5fdc1ed03d2111c5fd45d78bae177c1f842cf820a)) (q (ReplayFast.packedGroup 6 0xe144ed8321013a1dac473434f80d223840aa83dd07c205141e983e3064a0c7c04e87a3119227c44fa89ef11ce276c285808f07560ea437a86e50de20fa41f5834f06a20e1c1c4813a8f4701a40aa8145064a027418f83e30f46281419ec8f1067a278a3d1c06902aa0514192809d063e23841f1850b074e170650088ed067a277a285c27900d205540a28325013a0f741ef83e310fe228437983630412258a091c8e100d205140a583df128624ec09a893f074e1e8c49d894311c224fc1d3806907ba0f7c091893711420f0c453850b06950c4618885c08a8f0e141a685468aef214c1ee83e10aee227a429c3dd07c2127e1cd8c3e862305540a283e3064a0c7c47a8a0913ce0c445118345066e249404e89f9067b023c1a686e486230cf418f89e714120c444ea88e1142a14841dd8853068e0cec515851713f213fc1a6849e90a70eec504832511ea0c444ea8155028a052c4928139013a023c091869886230cf44298a23062209dc4a2476b811e1bd2188c33d11c2285418883dd07c21dac50e80eb11ea0c844f3838514120f9c44d4853867a238450a831107ba0f841ef83e30a1a0f440988337128a28244fc876b143a03ac47a832113ce20de1c2834d10f91dae188832511ea03a44e145c3805a109418a45c18a4a17041ee83e10622287461f84d71155170650e831107c214941cb839b09ae227a24fc3df07c6223c1d3833b13f10cf619e8345144628b4294852107ba0f8c50483471456144423b84f9115a221c1b088b0867b0c441ee8525067a0c9450e84d1093e0e642bbc3971155127e516833d064a287429284d1093e27e429083dd07c20cdc19c8a23141228ac28883e709f222e224fc321093e279a2a3c3e107c621f224fc31107c20f8c504834d110a0e6443e433d924a28b42908155028a23d419e89f91412027419b8339011e288c515851109f21bea19ec49f11ea24940aa814514120274047834d13ce0cf42a38a230a520f7437a8361068611dc37b454987c20f7c1be8bdb002a101c5dd454787760e9c2a38a14867b0c7c19e4547944624940a2814b11a2251409a811f0d31127e47a892502aa05141f18a09013a023c372441b8b820fe219ec31107ba0f8429283df143a134419e883711690cf61ee83e107be0e64429403180622eea188c311068a14a44ac844b08ee28243b589f902aa0f740a283e3067a2204454834d06ca279c4a586f4867b14a44ac844b08ee28243b589f9067a05540a2841b069a0d841b189e712961bda20dc155028a0f8c441836711fe1b92188c311142a106c516895908961dac4fc852107be288c28883a709f2229a188c76b13f20f841ef837d17b600542038bbb13ce0c444b0841b145a2564225876b13f214841f183f9124a0d14511851109f2221a188c3df07c20df400a8bdb080e2eec4f3841b145a23444a280bd135e02a4242818112b210643b589f908760c2c47985c30a9217043028577093e0c445118345124a016401185468837106c4708a1488370cf44ba8a1d064a1d1c19288f512b2270c18f89e712f2249c20d8021076a24ba4bcc1c5124d25d619e88f302a205141c9838513ce0c8407e497386c2228a373c08f069a1b9a4b6c069028a052c1ef80c1023e04d41d387a292b328ac4ac83431445143e28783d092b325643b588d1142a27e41d383dd07be0f8c450887f14120f9c1a68a1d063e279a4acc33d02a2051407d83250e8d1dae3b5833b12b224924b5c3dd07be1eac45383bf115925a6139851692b3253c10289a2929f0f7c1f18067088e0cd23b5c33914551d660478698898f14341e8433d8ed628740aa814512b2249419e89f90eb2279c1918a09013a23d40478682867b131c294833d129d1d663ac8961869a28223acc3e30eb12576047834d0d01256626385290692253a3b5c5250726135c3b5494f941211dc3bb494b864202723bbc3dd07c61d843ac83610ec51dc615284ce8ed723cc1ee83e1074628743b283950ec11d2e1f083df0179131e51185210a4a0f7c3a584d30ed614541748771098e1dbc1df871c898f270c292874b09a628b42638bdf14391dc61ee87608ed7288c1ee894b07be1d7a3a5ca230e961c5238bc7170eee1dac1e187708eef0efc1e087768e2b0f741ef875f0ec20efc38a474b944614840a2814b07be25644ea8305027204dc13888d1057e28541648517068227e41d3875e85930f7c4a787510e960b243b8495987be0ba43af894f87ba252e3b083bd0ecd249e13c896a91e70f843ae88f314460f841ef889907ba226c1df87a102aa0514504891900e223fa479c3e107ba226c1f1887d124e23cc44e492787c20f7444d852902aa0514504847712320d2447f492388aa11e248cc3e107c621f41b186f0920f14a423c48ff809e027247bc52908f923ce1b08a0891cb02cc1c048d187c20f7c46848e1891e2f6a468c0b306f9232e4898bd71209140e298850290331eac3a6c3bd0f451c7e0c2818303ad1c661708bd48e2f1c5c38f87188dff073c5d646fd827a2fca308c6fd0dfd080620a82008b230abc0f74579805a065a1fcc05907f11276210802b06290fe621d832e86bf108c616435d84ae16442bc423d805206cc1fc41f1898a12720d4c2ff0fad054e210814388da10c202bc42100b5000e02b800280b711cc2184057841625e2002c0ed018d) (ReplayFast.packedGroup 6 0x172c47143738846108418f898102a21494148841f0b82069c1b985cb83a62f721b9c423084215d407a83510a8a03a42e081a706e60c7c290814b0a4a2f7c2698275094e0afc4e58767059a1d222e0c0f506a2108c210857507f6107c1f083e3038e06342c085570b962f5c19188d701d217022e5c423084215d40e380f506a2269c05483250c1a15121b9c1510a4a0a442108423083e1d1c191898100a62f7207ac1510a4a0a4421184210aea0fec20f80c10262069c0e3837301ce03d42a28021031a16042ab85c11302010401381dd035517065dd8027008115161f083e311c62f5c46b4373884610842ba80c10262069c0e385c117be13041c383730a8a008418f832511c5151621083fb031a15f42a2843708da0c7c4ee45c187ba0f8429284d3074515d61f083e3136a2f5c4bd450b8392172a27fc3e107c6232a27ecba30a9d069e1f083e3034d0fae02f81ec870f0b04468801507d60d0c19c83471242245c48e831f070d0fae1f582c111a200540a8852507be0f8c1a18339068e248448d8271122e2414489891d069a242c14a83a7121a0a0c42043eb8582234400a83eb068e24721f5c3e307c22f5c00a83df068e0d0c48989210672246c1f589168583005447e82c1068e251a02dc4170386016a27dc3df07c6018419a42c18262082c496413182620d14098801511fa0c440a88525121a0b04149890504f2134c49584c5108e0a0c136890a858324341a18929062214a40a285251772073423c846f0582074c13c84d3125613143fa42c188de05540a2809b10d60ac612386f68263148415882c112d20b04158857504f204c45178a2709fe142a098c4fb09f213f409844fb944a13ec13989d28aeb0b04158852908f20c44292827909a605145dc88b108de28bc4e384c5049221ea2a4c9fd074e285a160c9430562251c160894909f21484288801511fa15242ba83bf0b8201c44a383110a52051423c846f0e1a091c5dc88788b83251c188852908f211bc3d84575928e0c4429483df08f211bc4604549928e0c4429483dd08f211bc46242c18562251c13a820f126d0ac600a82b1002a0d1c47e42b18a52148413982b1088209e428a847d08ad0ac62a482730296148416083110a4a09e413684d30a2a0d1c484890f1256242c158890c8a930d1c49042b189fa0ac42628860802b00544a782090a9207dc4a882730b8115260fb89328a3711b404786f68a1f0f9c454437d8aea146a1b9c3e107c6108c210837c802b082400a4123864a234a00ac123042200544b7820d026309cc4eb401586e6126400a812311a20f741ef8549041a255c098850e8a9314840a5852504e6063c13682bf092e15242e0c20d03ee265a2a4c52902aa11040f585f9033e08ba2a1c34d0b850dce00a8123041a150c1b9827912ad150e4b8850b84e62762263c06902aa05144f780a101221bda0cbc423005206f40cb43ab87c20f8c015802906fb27ac5eb899086e704c41ee83df098d0cf622081ee834f108c2108143929a2f5c4ad41239276048c49e834d127a01a4188852902aa05141f181a6824724ec00a83111272048c0a18343128d050e1f183e117ae24c419088cf005206f400e8549127e05fc02c830b06a2104c21d833d0bee050c49e433d8a7e0dcc2f6412392720c844678069062214a40aa814507be0d0c49e809d128e11dc047846d0e01005603481450296048c19e8943127604d400a435187c20f8c211842112622f5c49c401592920c441ee8525002a250426884c306a222ac1df87a886a30f7c4524015802a24fc1d3893d00d205540a283df07c60c7c1928939119e0274373401580b20c2c1f083df017a24d45ed837d0302101c0538015064a2eec4678939127a00741a6802b0a8616d424e433d824601a40aa814507c60cf446883510756142c18f8325013a1704091833d06a20e9c1d5852507be134c452450b91a214941ef84d10ed6142c1ee88ab07ce28023d1c8ed0642277a3b5c3df1422142e1d388a487570cf4091835111a2142c1ee83e107be1dac51083ab14311dae034831109860e1c50846f18de2131426189be8de3288426589c88a1713044688069062205541ee83e1028a0f7c1f183a301ea0c7c04e850b143223ec50789ed074e1b9a285c3df07c613144dd89b9136a0fae1d383e9869a21fa1a8c31113fe0ebc1a884c5136d0ebe29284d286a301a40aa83dd07c205141f1835113e60e8c45589ef01ea027461a435191a20e4c1a843ad875e0eb409d43d387c20f8c4c48bd713c10eae1d388a1072a22621d4c3e107c626545eb89ec86e30f841ef88e4867b0c444688a1313ea01a40aa814507c628141b88a1b064a0c7c04e833c869f262c5eb89e282470d3c09143898882115a1a7c8e106220d3c1a883891436284c1b8ca0500b20c2c1f083e307520dc441b89e286e32814034815507c205141ef83e317ae0c844c5809d11e205fc01481bd12320074047803f0de6153c1b8853e87532814034815507ba0f840a2889b070a278c190809d0ed623c21c4c8e100d205541ee814507c60e245088a0107ce22041a689df064202743b588ec871301a41c3c3a702aa0f740a283df07c621fc450838707ce0d341b189e112961bca1c3c3dd07be22841f088990a4a280c1ca84d711490d46034815507ba0f840a289f113e627d44f783e71136))) (q (q (ReplayFast.packedGroup 6 0x1f40ab415382d2058c3ba413380be07ba091c1770141031e29b81650bae2952058c031028a052c05888e10246031c48f8a11002a03040998135002a286c08f852907ba0f8c4b687a50f3e27cc19c8a0308ee0d843d341338a520f8c19b834313e6287c23b811d823a280a063c8e1006214a41f18133018e284c19b834313e2285c23b8a01023b0d342368882818f04cc0188123018e030400a8921066e245c2a3891a818f00c41c283dd07c20f8c16080ab018e0d0c43e889b120e22741b0846f1419031e16080f50062048c09983e1028a052c49081350f4204744e9827512ce031c07689c0818f008c10b80c7144a158419c854113ea28141a68312826700c40918153070a0eec1ee83e1028a052c09987a1026a030400a889b07ce246a099c38507ba0f8409983bf1135054e1dd812311c20f740a2814b123a005408f80c1026a06a4500412391c200c41a28123067614a41f083e3068e11dc0a98a05142627d451281f188da0d341c2888882a714a423b83dd07c6054c2a481fb13e207c450041fb87c20e141d3889d08da27ba0a9c1330a5211dc1ee83df142e280423683e7117904ce1f083df070a2262091c34506762384058803107be0f8c4f98a1b14220e9c1a38907143e280c236834d111902c60998123006214a41ee83e304e200ac13f801f0162112c2098477053a054c23685ff110622a42ab8363007d02c613f8271064a04cc09188e103f6258c05889b883f703040188155028a052c164809d06a20d341b88337026a0ce449481fb14490dc629483dd122e023c37a836108fa131a1a8c0f507ba0f8c24e88810dca150404783670bee240420b843085930f7c1f1834506760d1c51289fd0a920fa213fc03104e200ac099812311c20f741ef83e3002a0e1c483827f12de28344948021068a0cec51289fd0a920d3424e888b111a16ec1b38559007d09fe00a82710266048c13f829d8416258a13fc4130062054c2fb8541093a0d3413f8901122e253c0ff890884ff0cec105895e84e30c94470803107be0f8c4768271002a23341a383450676241c47c88f111ce23ac236834d074e2232138c8e1064a23b401888eb04fe23e4483846d04e109fe1a3834306722334478896d11cd09c6475815507ba05141f1888311520d341b188e70dee0cec04e413382aa0f740a283e302620304192874711ee04cc13888eb014611cc37b888306c622a213ec7dd0fc60d843f24271826203a44dc8155028a028c23980930ded04ce0aa81450ec62ee4051874f049e1a0a091c12304f204c4290815107ba0f840a2814b0a4a0c941378275060a1d1c14882bf0746129c099813704e2074446f88f10592048414e879284e30f741ef89b31382048440c87a48247048c0e189528247071c0e8812284d314dc5d8417d81ce05f20fdc11f0eb107c61f3846d069a22420d4c3e70f49069e4958217145d062e48f8217143d050e10b88f882670f740a2814b07be0d1409983d0814f007c48840318316029c0a181310062151406088f70e8e27743bb80e90ae9062e0538143026200c41f183e117ae03042a2852902a20f740a2831f07a603e44c280eb0ec20f9c3bb898b068611da0a1c3e107c6050a053c0310a8a14940c581c9014e0ea42ba84d303ba13143f3417d89822f7a053c0a7006215140e482c1031605142ba8bb903ba1f3c13b82ff02f9029e01885450392029c3068574814f02ac05480a706a212540f8417d87c20f8c0d340b18392105c306800d122900c619089dd06422604294814508fa11cc01889cb060a02c44ad81d30aea07340d440b1864209fc018c321006209d44ad80f504ee0b040128270814f0f841ef80a701560e041a84031875202c41908030817b0f741f1857711561d940278c3481630f841ef8483090a0d4405e81f0806307ec4ad817d130200bc1d4841500621024203840501ea09a413e8015058213fc1b884fb06a2276c18685ed087a266c02f801b014e02c42c881f084fb07ec1b9895a84d317dc0e1841501ea0c941e984c3086507ee30a8980806300c44c081fb0c2a256a0fdc27d03e200c4244899b083e0b0413481fb1395122613e81f1006226040178185083e005416084ff0162017c00d441f84fa07c43a583510aea00940e38417031a16042b38005064a0f4a002c0ab000909f60188981005e03d4294815502a214941298291035606b40d781d312b608b420b827d0752107c0548025031a15ec47083510912164410484fe8b23253c4ed830b00be02940c085ed04ae10e42c8441f9302074c4ad8015058213fc02f841f04ff081c4e5427d9302074c24c827f04fa030400a84ff00be107e097805100e50dce01280f513ba09c620b81c300b6304c0c641f187c20f8c13841a793962f5c4bf40f5884610842ba81f10262069c0e380f507a6132c29284d702a205142bb876518ae1f9a138c9a717ae25da0f8c151028a03d406080fb0842108c1e9857501da149426b84cb0ec903d621184210aea03d43a583250a8a07440f8827106a202ac306826f034d0d461f083e3130e2f5c4ef427183e203d413882c083e3108c2108575064a15140e883fb07520d4409881a7004206342bf860503e10d4629284d3064a0f741f080c10e8e0e8a0f8c3fb07fe07c207ac4230842107c0a88525052203d41a8831f13020dcc012801f034e) (ReplayFast.packedGroup 6 0x1164122824b0d56235c352836102ca0e6c2bb86b908de17023fbc7df04861baa359c6b308c62f2c0c38185045205045dc87d98fb2190c12386648fb30924125863a8d670e2c5e546b1830e06140c48c2a8d1f1a3c3fb45938d6222fa2c7c7d9048a092c35940db81b62ff407b826d03b9152e0b3836307e10a261618149110611fa0c9c45d0a3e097c2c74101895a0344179852f02b6164c2a585f105160a2408081928b1f163c15e811303d9249e5fd82c28c0b0f0c30285e307d91616225847e84a7094c2c248f58a6e23d2492c8f30551246616c858f027a0c122c7c51f057e062412f82a889bb0534051439f8a46095e25384d281e30e7c08d40c3873605941ea84ad01a20bc429a83c307da178c2ef856d0b2a31442f880f105120a2c26e80c3003e095c014803f0aae163a48ac43f08ad24460c28189051d243e22183ea9217312430449098a462ee409f88f2920b094c2f148ff84be0afa47ec58506ad23ee06b8bc08af701442c64253854a094c24c8c388a8f066c2a3426583360a542bd82650265151e12d828e899f034430c882f0a8e133a09dc4e3020a04ea2f4cbb9033617a247bc13f177123d64178c1917d523ce12d829084a712bc06a851f0a4617642ca825291d3099415f438b830e06142bd42538716307c1b78253092d239625084d291c7128c452429d85ca0c0a0e5c1cb0539203e4078233046a1f3a1e4c3c9076d2056027809e8e931d2411a82330fb51d2640a82410f81137e26f874891bf13a41bf480f901a09043dd47bd8f7a08cc46f47bd901e09043de453385a60a9c299462b8c561402390c721048208cc39947218e4208d439248df846a1f5226fc1f304162d521aec1c30362293a0c9c4df03260d7246cc8d9164206c459b45b9820a16e246cc1c303722bba0e0c10501a2184a0dbc1cf036e07045784301973a0c023dbc679046a19fa2f7c5ef11b11ae61cd853707e11aa63db86a9048208cc35c46a98f6e1a8c11a86a88f6f090c12382370f6d140e3158502918323043f848d7848a092c33b48cf81aa0e2a464c60718011fde46487828fb31fdc121870c8faf1b34421884d106a1f5c3ca460581a215b415280f3039e133a2bbc1650a761ac4122839b0d5615dc12586a501a21f6441785478a8e1812465c24306c61f7a464c2430d39230612187048d57092c35546b1848a1ac22b8c57107d91fb61cb87ec917f1fd4121870a917b2afc2628ac2917722ec53d81f3152522ee10481f715e922e63828237105122d634e82370f1d229629184d2913b08e412586c0913708e412586b4911f092c11c86bc8b0b1614212461981a214d45f58c3b08e615bc30c84ce911b05ac5f84889854e0a644254885840e083454345e587860b542f2457786c205942bb488382460d2456a487b8336075a430c14705290ec6068828886ff057c1658b9082230edc1d8811106fd214e36682471079211e29e8bab06e5210643b875510ea20de29b882f82ca0a2c1cd88be9033206411c82490e6520663aa82350e7520461cb889c8fcf172c46c45778a7615dc1f847dd80a2077205cc0b902ad1f661b08bea8af3024c0794425884a15e2312c1070c4a13821dac3b5007d1d1e124874686fb0f541be83a8824f0f0c1c08571024d1f5e1b1862d89c60f0c316468f848a092c347403597ae00d411447bf91861de41cb88ba8f63092412586dc8f53092412586e08f4307e457a4539821e011a0b1c53902c51e7641782370e151ac6358824b0fe91e4e556821116f1189e3138249049608e435c4771972e2dcc2378b708e8f1f341b087d48e7b00dc0d545678ace0904122887686031cf43a3416382c60c02372c70b048e21da2c8c6e5049608e412286a2883f164414f8249083d1dae5918211150518263048249047209143db47678dce22ba304c6090fae08d43df4759948a06e45254749964e07e457f4747960607dc54646078106181a2c1c423032e160c218473d842207e453c46ff848e21941b188748dcf1d8c1cd88a88b93091c43a886510ee059c03a83630a6e0d5c2e483f08dcb1b9435782330d7d1b9611b82430f7d18ce34482370e75189e474873c8c13090411988108b23164414f86ae8a8f007c2a345d78c12175a306c39b04d11826239847115d1175e573846f15c915ae628856a8b7312b4068813a8b0b16142dc83168b6305a42eb45618ac216c4595456188de1582303c05f045118165f683f08bf3053404d45e58f3a2edc1b945d78a7a30441b945cb97a600fa267c4ad099d17062f184ad0ee116c62388b208b23091c12187d68af701fc11445778bca181c23a45678fea09243ec456188e62c8a2a4c07f02d6028a2a3c029032e13f627e803e8a8b13ec120887905ae1e6a27dc7f705a61f5a263c4c7041e083454644c794fa084458d449582d6026a244ca6109f2296a21ec43d041e07d45a9443d970207e45a3441f84961aa2204c51f08f9101e0b2862687eb104c37f43e986c6309a1e9cc45171d0ea60af8c4a866713dc19942c998a618220fdc2370591031e1ca80c6804b00940c640e181c207ea1afc1bd06bd0e060af8c0c86e714f42d84371818204c21a8c13d02920282164c2330c650a7652381bf039a292a144c4ad05110a4e02f805d045909fe23f8271868e027a0b7c16f07e907ee0d082928397072c52341a982d6)) (q (ReplayFast.packedGroup 6 0x204a080c237046a1b82067c179053a026e08d809b019e3124230823705e6116429187090c7e1ba429782a907b6188c48c869b17721b5409f8c0b09c623cc2d186cb095a17d2067c09b012a00d462488b88137046c11b809b1892188c34c409b82360254624839b0a6e059411b809b1232033c1508bb9027e070436886c50786169c60540cf9232118411b845905621bec1cd853702ca0f5417983c307da178c2ef8595054a168460586350c721b1436984ad076201e42f884cd090e126c080409b846e1c341e183ed0606177c16c85a118161b5a03dc52b0a5207b402f807b02ae026c067803b01e50e761e1853704d20a4610884e084c30a445dc411b853a046a0b1cacd03f22b4208dcc4902350566602878a8237025401a852302360a845dc813f02da05643c288b50c9624920acc303058a2ee409f815902c607043fe86b5100214dc1cd806b12320ea408287f88383148c488892482c70b1441488310d7e14dc1cd806b05b20ea408288068237025401a82610382046c0b186230f19058e23086230d221e140b183e50f110706130845902b60e74230891903821af441688170ffa201429784e307b601d417885b88383056c1ea85370736070418182c507d21b0c35a86b70786138c17884ad0c520fb21f4c39b0a6e056c03583e9020a0ea440083e510390ea61e1857107510fa63fc880307cb0d8c47a41c1873614dc0ad81c10d461b0c30286b48383090c3e087b90f661ed41e1807505e207021cec15b105220c42c886bf0ffe14dc1cd83c301a20fb42f188f50ada15e2130c2610562046a130c2610563148c5dc8911027e2492130c15b105220c435f853707360f0c03583ed06060b642f088df100d058e34882430ef9046e311878e818f07e454d40c3888607aa04ac035012a08e4124880c812b31242358627113a02540bc888e812b11ac313829d0736059412582390d8611ac313824b047202543118690812b113429a846b0c4e092c11c82d707860fb42f083030c1e0b6428086b6806b118c01a80c3012a031c3aa8773048e0904344857b0e59025604a82b118060982043c013010e300204ac0c308c60984158816308c6030c063826105620f9412082a7023615ec1c9839d0b1a13ec3f5803b01290f96231886a8563118c06382b108c6031c061886a84c3031c01a84631151058e2bd8566818f00d406182450492031c434857b0f9d031e3d880c39892031c01a8463018605e43b9413b82f21a1a063c463006a031c09d8179118504ee624824b018e00d40bc8706818f188c624829d018e00d40bc846308d2116446087ad1122231438285e902b60f6c297807510920c0c17884ad01a20b6409d885c81a7082c1048a74818f3124061c24b006a05e437a409581a6058a01ac463018e1d8c0638463115e030c0638095006a014423187e5048221aa01ac0c3018e1acc2318523092e151c01a82a1111220f201ac0950d66125c04f807f07ca01bc13081dd03b6103c231846708d2147c2918225033a006c1f4827500690fa61f48915094b129410781f51681129659c81f916d10986207826104be309400d4497818e118c0c781cb0fc90a4609f8290806b125c1bc803508cb0e8c19343e9894a09921dccb9917990dbe6218c40853f0c9426f40c7818e0924061886c84cb147c28983490a29094e10581f315a5031e063824901861d3a063c24908d2030c063836110c5031e06180c704a60a84124883884a7025410d808b048a092406380c31072059435c85e3054a0e6c29d84ce824f099c0ee40c78492091404a86b308ca148c0638c49024e1c92063c53b0492091435983e507aa11a428f84590a460594061854704b61d1c35c85df051e23cc0718225028e1f4416184ab018e1f24628836f0fb6129424b412780a201fc051809f027e0992061cc49012b0f941ea846308d2030c12986e5117e224c44a870b0ef22ee418185e900ea059c0b682c510961ebc17880d100d60b64172885f118e041429883c3024e0e0430980eb0129094e06186b308c611a428f84590a6e171c12986890e8a1d6c12384ad0eaa2ee4181813d02da0b1438d806b053e152c1f482690bc60ca43b685d907720dbc1ba88cf0ed10a7e1f286e684a7171c06186b308c615ac14f88530542094c37b456b8b8e030c35984630dee0c0c1628bb902da0e6c0b2853708c611a416c82e50b820a8406884ad073614dc1ea846308d211642bb88f506c6024c42b88970ad630ea2e0c8430f2a1f5c41a884d0a9607e430b457788c611a42e087f681870f9423184690496030c3d488930d162ee4181816502da0b1434f82d905ca1b642e4870e8187092c1248469018619fc3408bb906060d840ac816d0cea0b1416c82e50cfa172434640c38b8e092c124846308d2030c20f86db0d8e0d8447a40c382ca171c125846917720c0c0b682c501860a8416c82e50c59030e18182c5177205b41cd81650b8e092c122846908b215dc16c82e50c5a186447a83610d2e030c377462d8d921a4c36286d106c21726226862c8b8f1acc23185230b8e151c20f45c792121aca129c53707ca118c234821b08b2091c0b386ff0eaa210435c839b0bc6094c2e445c1873614dc231846904361164121854b0b8224143e245c1873614dc46582430a9601d43e285df105e171c47e457788c6164c29b84690436) (ReplayFast.packedGroup 6 0x2eba0a9c3a90eae054c123868a82a7054c38e807f1119054e16a81530ef10b561d4834e82a70fd43bd83a90eae0b5419587750786054c298846300a2027c03484090ede16143124409827a11fc204834906820eda231c3a90eae090439743f587521d5c03f8241185e1cba1d4c3a918921a2a1d4c24b04621de2195c32b0d16092c5f78778865700d41d4832b0ef10ea603f812315aa0d2423d434f84921d5a195c57b048a1cba17ac0e10ef10966624868304b2090c393425998921a0c323832b0eca0d3c3b182591772051417a8463175e0ea4229819f008a104422684d2869f3124125868286573124341832b04961d8a195c4c10461096611b873684ab13c447f4231806a11f20ccc4b509ad02a60c38230814b0964146400d88460a0c0dd84330bee2e8c0528199001a0952051c52908fa12ac4b380a311e205540a2818f03a608bc5dc80510c4d028e25589670262007c1a7803b01520c4407a8a050a5205540a283df07c611f40518473039e024c37586410c8a00fc380854f0ab214fc300832b07ea27d419c8a24869f0f841f1802900560d3a255c4ab04122482255c20b068e2892054c0ab015226b43a58a12893f14c4281449b85f6119c2964497855211f2249c26b01c5045608a8b9a892309d413782be891b1234153829b0e8512363a882a110750f2e1e583f28917045c5ff446185ca0c121edc4ef09e610421ecc4610b0d0f5e2e785b687ab0f6c1eb83d907aa22cc18c888a838f00fc2ac85d4804b071c01244878b9e17ea0b4c169108d030e06188d50b0d0be617c84b50a5911be5c981ac88bb0ae4614445189261244296444d891a122c2964443937e26f40ab4045896612c4208404388a212c44724001808a0004021440f85be30da1f6cc4f00361f0c017822e836306c40df8b308463061411843e5891e0dea09dc13b048e0f9209dc13b0db90fa6123870a87cb1ec443543c78f5221da1dac40508ad0ec60588310875b00ac2378413039e1f9a1d4cbb90282290212fc4b911e5086625c8546842b0f5c1d6420584be22aa0fec1fd0407081410c8203042a29e2102c20514fa07fc54a4205842e08121ccc7f30fd20e64395439d873a22a21cfc8690f320efc433400f801e01b21cec8110ec50e061c0872f072a1ca21c0c39b0fd9084e1098a9c852b105c0158294840b081410c8af686bb065c00e802909f90ac606b8722854b0e7c01a41b7836e0d743ac429d846a1ee214ac021076902e60c480b885231dac1058ac104121daa144c183003507f655d8b4d03fa2c6a12fc89f072e1d92083c49f020e1d8212dc52f0736188205cc0b900350886110867b054e0a8436342218dc21a2c14c86ce8383039c3084193878618aa05cc52b0a5202d405c4113822614e2059c0b3019905663df819302b21dca0c9c39b073222da0acc3950ed1053e2378b7e828f051c239846f14c9051e531847114cd04fe3a2829b0ea90386444814e81b7038462340cf827e17e204ac13f09b901e6295851f0a52036a01ac09500f200d4067846302e6107a067c09500f200d40b986a8812b00d403c804f012a2fa44854095806a20541a3847e80f301e40678095048e04ee12486f6812b00d40b980cf0f6200d403c809481b72f640d640cf806a01345f480cf049208d403c8822819f00d406780db006a05cc40640db809a2fa2067c03500f208e404ac17310d501f61058b4c80f300d40b984630382148c0b8804d01b6117c231804d17ce01f40d681da806b00d403c8095019e312440c4095806a01e404a80cf18921c82083c3950eb90256067805104fd01e608380cf189201e411a809510d501e603c8107046a033c624886c824b06b40eb411b802e033203cc74100f1026e09e8c1a80f3033c624807880f705241614079806a041c11a80cf00f2203c602879880f3033c6248107046a21bc0838235006a01ec0ad80cf00f22b541dd852f013605dc22e8bfb0236041c11a865f0551046e09d884e8137302c08282a50b4a084456c4079806a041c11a809b00f201ee22e845f058a0b2c16b866710aa064c2084079819e026c0838235006a21a40ad845d08c208d428f84590a4614dc1cd88630cbe21bc03c82a906fe0f0c42783ed0bc6177c2f0811b0ada1624307839d04be219c08b82c303be0fac03d8221013e04fc0c8803b052a30ec06888388237147c29182a11072096c4798147027e249a083c095006a208c0678c490e8200d44128107019e00d4406824102b21eea083c0cf006a046c4108ad507760f1c413815b0a5e0b5c406881f0a66041c2d685ab0ae6183c14881248277147c12f8288823700d4413815b0a6e0e6c1e183ed0bd616bc299880c819f00d4067811b053a0ac40678237006a046c34686230cea04ec06782b1046e1a2c29782390d1200d408d837f123219f21bfc3c318160a942d282110ae60dfa158c035019e046c15881790e710ac633c824b0e76046c14e873f0562188c38842b188c21cd41b1806b07860e042f084e906fe2464398411b8f6e08dc1238732819f00d40e080cf023608dc37c42a585ae302c30f8500823700d404a811b0382033c3ce86c102f200d4419882b054a188c3c842a588c2206c1b1806b07860e042f0891909d20dfc40441c1838208d411b86dc83831aec123880c823700d414e87410c4d040608086c1048e)))) (q (q (q (ReplayFast.packedGroup 6 0x7fc0fe8867048e1bca0ffc137028a0b8c17483bb0296032c09a807104061bea0fec137028a0b8c1dd814b019604d403883dd077a1bd41238868825f1204241848517b626aa065c137018204bc065827702730f741f08525002a134c0838bdf123d04de0a583bb03fa04e409b89cf189a07fc1de86fb173e080e123886e83ff0f7c45382d30c46219a09bc139139e07f409b82030a420f7416982cd03fe0e9c10a885b129e103a0ffc3dd07be081209bc139077605140a5813711a2280209cc1fd077605140a5813711a231341ee81ff0272274410988ac840b188c438413982960eec62681fd03fe0f741f1888103fa052c1dd8c4d03fe080c0a2813907ba0f7c45086f5074e0784102821587ba2734109c2cd05a6216c5d08868840b14a41a0847884070f7445641ff87c607fc1de888706c61bea0ffc3df07c61bcc1b1887e83fb0eec0a2814b027214841a3851683f70f7c1f1897310fd07b6014802b006102960cd8219014a2f2c61141e186c60d9445441d588fa238c15440898e3e0222083c107040907261d084d68327019c22381ec8227097400d40af8386105c01080978056024c2e58056808f006417b8113008e026404b825d04f60afc29080ae82bb057419f848a831311cc04980010ab218040c3c43707f610d20c2c89d0f3904f609e8b2c82d30bec14988fb00e5059e1ec80a082b70894180413d8412082c56540d582be035208bc4eb0791009620b8024814b0374052410d80be117207fc21b00ea1f0a06ac531032502a6298837e80fb072414a407b82b6096a00cc187030603fc03a807d03c22bdc00c807b0416035200cc0ff022e02a400c407d8312061c03d830700f903fe00c80ff00e203fc00c807b079e0d4462640ff827a03fc086865e827b043409e82c70c7504f60c4818700f60c1c31b810d01fe196a08bc01900f60b9c3ec410d80f60b9c00c40ff847601d200cc01903ea07cc0b440198312061c03d8307003201f603e80ff0cb501f60c4818700f60c1c03a8bc5046e18da00cc019178a061c0c1807d05962bdc03d8075046a08e4105866501ab11545a6407d803201d45e282350c9900660c3807b00ea060c00c8073040601f4318823f0c9e035422a8183030e084c58140d580f6060c0c3845503f901f616584ee80f700640fd80d500f601f41dd8ad501aa01f40ea830301fe19341e1866281ff08d403a40d583f602a41818075046a08dc31d407d80fa0c0c03a80d5046a196a06ac1fb00ea061c0f08b4901fe03545a640ff830e060c0fd807503c2082c57b40d5869213ba03ec075046a061c0fd8183030a07fc07f80d503f6060c0c3810d00fa2bda086c21d00e903fe0c481870576043403483030c9a075408b86610782059c32b813d01fe0af426d81fb00ea0bcc0c2834907ee2d645a48b330cc60a1c10f853106f907fe27781fb83aa0c0c0c4818705a60b5c23482f10c99075603a8303046a199a0b4c075030606140c38af7043a2bb20b3c189030a061c15e82bb0a3a218206acb2f15da07fc59a40a980e213ba044c1fb00e901ee03984ee80eb0ac4279807507160d9c044836309f6190a03ac2b100ea06140c3838b0c3608a432181411772092431d407580ea022c12682b1030a061c30d822902821c7c32983050306006420681870c460b940398457060101d6279824d056201ec12782af05fa022427d8655015201d40b38183030a061c62782290a46116428f8149029a1ac432c80d505320754029864881ab14f4176837302d216c42d683bb072616a41ab8355061e0ca41c883b70cde19c425780d5042901ee158824f031206140c38c4f0c3608a428f807b0cb902260448185030e186c33644f389e60ac427d8673030a061c1c582290c7e05041278bb90cc513ee0c281870c3509361588185030e186c15880890716093427d83670c860d8c33644fb830a060c46c424d85620e2c2798673049a18fa1b3c4f3056202241b384fb0c7d0d9e27982b101120d9c1b2866889f70d8431e44698cce0b3432d40a98cca0b1c32e4089811211a405444f3879a0ac41c58185030e186c114814100322fd40398183030e0c04206845689df060c0c384e309d329f40fb8af689c707cc1048a948563060c0c282b103ae1942146c8f705190ac60c181850361045e08b84e2809b013415844b3857e0aec22283ea885b12cc21644e38312061c27b82c284c30c0c1338260869f14ec1b0845b0be6179c1a742f1821a0aea155c2f105da0aaa198c3a7066112d65bd8b7d069a2e02130c4b504c1042608480c9026d138658c81b915d9137e304841f006a0ea226ec22318120cf2267c2d10d41133623e841e89632f2c2088441045912b63d3886b11521794458437982b209141bc44ab887e11045f04463848209243f84409962a082455a43f58a46135a1f7c4a308210fa62508410878f0a4c039439988fe04ea1c0c3c70f520fa21bcc381073106d613a84d883630de40da81b115e106d60da83f4871f08bc520891486f307341fa431b88820fba06fc31b01be0e3c1bc841087eb06c457581b9161106c60e181b084b309643a743ef867a07ac031822e87b30a4c1f643a980fe08ba040c08107b10d3e0af83bf07dd0b562208132801b121400640c3858a081c263408583d20214061415382a60b543bc432b87c2305a0a9c15308aa) (ReplayFast.packedGroup 6 0x29c2a785530a82156c2ee834d16fa0cec19b8abb170e023c08f800f01890106074801f008100360c781af1712032c0c780f50bee17fc3008ba30aae167c5b480f914be074c59a800d15c603b4156823501fb10941908b7a801b09e41368b8d16b6105400640f981de000412382ac81eb063c5b480cb030e03d45c684150866108c59a81d314be092c12480ef01ef0004156859b0aa903d6065827904de2b8c5ad80ed01ea16642ce8ba30aae03dc52f81d3166a108c1418239032903de076824b000103d612482ac8197132c5b44005800a05a2060c00509b902f6002849a816f001422840b1800a1132055c00508dd028e00282f8813b00140d4407d800a2ed203bc005016d01ae0028128807b00145ec4031800a0b22016c005178500a6002852c804700140ab4015869a00ac0e3836a802310041ff832f00160c52002c03101460d0c0168029064200c40518345066e005400289e1143e247c4f9818b069a25941fc85bf0b6a00442e18988802318540144005802a00c4051833700520c84002802313da27fc1a680108047005401680050052149418884d1098602f200ac03101460cdc0168005141e28344f78a03083210ec0118015140100b61928028804700a419089dd070a0c441c98005141e0f8429284c309a2227a00ac02906422774184874b064a04bc4d48a0303020c4407a8403040100461c9802907ba0f8429283e310fa22041ca84d50179001601880a311c200a41f1832506420d141a1833706220ec4483803d002200144f08a1f023a27ca008c02900761e8c4f88a01142e150c1a6841b0b6d00160148031014623841928321068a0d0c19b8311120e00f400a80c102a20f741f08145000a27744f5846d01f60e72002c0290062028c470832506420d141a183370622241c01e801501560c3401183b102fe03e401685bb002215a402c8005136d00f61f083e3123e24a448b891b123a07c448940298062028c014803d068a233201ec029007a01aa014c07700d600a401880a3068a0d0c04e807d034d027601880a3068a039c074813880fb01ac01481c5004210740c685810aae157c081892f0756085c27f407780d600a40e280770062028c0108343068a062c18880cb01ea05f441f407780d600a407780ca80d701dc0a883dd07c20514292806b01fa259426b810680d701dc46980290062028c0aa8151028a0f8c03580c101d203dc18f8345066e256c480809d12be25744b1406b80ee24b403b80310146030400a8345120100f60ec8142805305140a880b111ba01dc4a98155029600a403584430062028c18f8345062226d44dc890d011e01f2014c0290aa215f428583108053008401880a3005215d4015803d1372023c0af4103804208f2065c311076206cc28540b1806206dc051407780ee05441ee83e1028a02c41b880f70746041c06583110de21d92058c3af00ef0c4401880a30a5205540a281bb00ee0d141a1890d1372027423b851b138d01de0a2815106e203dc09880b1037606f40f6801f11c203a4020854f17460d7c141807704de26aa03bc0b1037a04c407481ed003e01042a78ba306be0a0c2aa85650062028c1ee83df0156001406280770232104c1e8850904de26c203bc0ab061a03a405881bd03da007c0bf80f50062028c1ee814507be01042a785550ab22e8c29f85650b3618041af819700ee03141558433050a0a6c08c810309920f44309850d060a1d4a0ddc0b102fe03d401880a311c2237447681bb066e0c341a188e711d623e4209846d087610c413785f70f2e236a0f0c255082107660188343014506ce30e8029804200a40d98040836f00540afc345121904de3438685072a1a2a082c0710c4d032e0aa8151028a052c06540f9870a0c5a065c44311de03a44a0406b81d603b446e4031826e0b040a8806b028a057c07c80cb02aa052c01888ef01d2110a018c15100d6051409b815f01f200c408283dd07c2129c08340cb81961c520afc529020a00c449183b1062204dc03580cb02aa05441ee83e1028a052c29283df07c603ec26b81070886280c0dd877704fa014444982a708c20e7a09bc0c1006204141dd852104ee0e1c28b406b8062032c1ee83df064a0ec40c8806b06e207640db87810fc60efc3f0406b864a05140a8806b01ee2f7a035c031094e0412018c521077604142888031068211540aa814507be01ac451824b01421bca035c0cb0a420eec082851108aa00c41f18341026e05541ee8145077e220403581e102bd01ae0aa83dd028a246c035815f81421bd209bc155028a1e9c12580a10d31041606581fd12d500c606583bb0a420f741ef81fd12d6145422a813700621e9c12482e5073d00c629083bb019607f44b5851508aa112c1ee83e107be0f8c0ff83bf02be226443f81fb114614ec124839f05ba2164177810500620d4c2038202806314ec1ef83e1113200c430585e707e20e5c101c1730ebd00c61ef83e310fe116c29d852908ea092c01882390de606441d4881e83ff14841dd80cb03fa25ac28a845507ba22a41ee82e503fd04de29083bb019607f44b5851508aa0f7409b82e5115207fe124886883fb032c1ee83df03fa1d343d241fd87ba0f7c1e183c1114104de22a8137077e07ec4f7413788aa032c1f187a70f3e0d844f740cb826e051417183bb0296032c09a807107be)) (q (ReplayFast.packedGroup 6 0x17dc5d18321084a2c32008c0211632002c00c802100ce2c6c0fc8af700be00bc00d804304462c4423882fb082601b4045809900ee0c845898c33161a0c34210807d161e03c421d866b06d617342a085b3002217b203ec05f088e2f3c0ae833480db002c0108067163607e457b805f00e62e7c09d4005883e01540b6800480cf0d1c00540638a8616ec2db854d0b9e1094121824506d50166017841f17ca0152005c04317de010c005809f00a20c8461980490042020403f80a102d60d4403180e100b229f45418a7f08e6151403382d104821e0a033ca7d003221943cd834d05962a04428806702262f5202cc0430016027c1908c330042020403f8123098e08345888473064a2c5419c834301e2047458b401d85f60162005c021003a0834541800b1462024c5458473098e010c0368a3115062a2c53f833915020d3424e83d706d501e60ee86ae80db083454180931516073c239821b063e2a1c1a18a8901960f9c2ea85d10b16176c12882d105a60f12005c021003a08341908a7f15162a0c23984c7151610845418325150e0ce41a18a8115120d341f383690b9a174c2a085b30bfe1774189800b07060e14197832d150a0ff41d2842f07ca01e202cc0b109610076010801d15da13840218c2114fa131c58c821b1622024403e835d1491007601080e10086088c53e84c7088202bc524801d011a2c640e78019162211cc1a18339162e0d6c5878059002a2c342158bd709620c7c25b8b1501be0f9c1b685d50ab21574000806d01ce03ac08c80cd159d02be0108a7d098e010c588809106720d6c03ec321064a2c54588834306722c5c07883e707e61ba202dc0b9057d0086057820b040e008459a80430436081c1058b890846105c0e18b8108e6016c2c185f714be2e8c07e402180fa082c10381f3015e2d3402182231712105c0e182091576037452f802114be022c5c48b8108fe2f9c2c68473012e2dec1a28b87063e2e0c1f386e706da121c0c340dd9712070c23f8b8108e601443f2407d815e11fc06e406b80be01ac096803700f90376057820704162e245c08473082e070c0f98b4d04122aec1a285bd170e037452f80210126025c5bd831f170605bc08340dd970e2e041928b8302de143a057c04317de02ba06cc01901dd03061d388a2815f0d1c05740b580be0b54112807f05f6006404c8167021e030406c80b50e7a2f541da40af815e082410380431572027c02881c31566027c239832118661f7c19c80dc81df0e3c117803517961284132402d808a00b2057c347040e082455c80ef0882010c559847308ae0d0c19c8ab706b602bc51c8321064a037407c83cb023b0f9c44840af840e08245598473015e024c557831f01f20f2c083c3e70e09040e01a8915084e0fa413240ef840e03ba080c47f01eb189c028860881e32c3c1a68b0c81c313a40fa820d14f1020658c820d151501e62618a8e80c705d4050404782e20282021c043008e0772021c0470086018c5e280f4808f010c0c9804701e22c3c0318bc501c20144304832101022c34588834d00f103c60318bc50086011c07080f103ba011c070804300c62f1407880f58c12027c618847e81e30824105819300a21824190808100f2037461884b481bb2ac4557834d156501e614e87cc80c7041c0ee83030086018c083804b03ae030c263844103d6307403280790c4d018e08381dd020e012c02181d701860c0c03140c387d6017c202811f03d1018e0838627008608241058047157630742208065020607aa021c0430fba03d40238043163207740eb804b064a0c0c02380f512aa03740618b1509960402021c0f5008e2bdc0238b1903ee29f40fc8b1b020e2f14304846b01c2006403184c101e2061c23e84970f7a17dc291845f114a0fd424785b303920d04021849907262c4c3908b0f0e920594198849e81eb07cc023820b169a03be1a384e280c7041c5e282310c11011e03187dd008d018e07a8047820e0474031804681872f240cc803d0359018e0ee847d064a0fd2023c0dd05fe041c181898f006a07d41038047041a29e41078b03160207742658aff06822bec1918afd06b22be41a686db046e202a023c0dd05fe00640238c1d180e1104009806300ca07ac0948bc5026204e409f80c301dd04fe27680450052117c0214139825204c45e28047183a018c06e87dd006a0bfc49180ef8e920b5c4468787046603ba098c129178a011c097cc3117f21822094c047088207ac60e8065020e0474081c0130187075c03cc47d0032147c15488e900f1011e061890f008e040c08340478186017c0f4890f008d047e00c801b035a043c13184b2808f11e4023811d8606189a023c0c3008e0772083c3030d51040e5e2847b0c11037606e820703ea083c1068af5161630c453d40f9910a102207acbc5101d03be3bf82350ef9038606e81bf039a2c6206ecb0703e6082c1048b3916d230c454f40cb95162a0c5448a8707ce11cc1b640c581c204fc17a40a781ba02fa047c17100fe008a007c00f15c62da41928a5f00562e02007c00f16d1015e01b8033004500ae02b802b1705015e0e8831f16f609e45c6841500ae025c2fb801d0a822aec24e833b069a2df2015c1d101de132c0c4400f801e0c9452f400f801e158c2a8831f17122dec0e880a6801f007c074831f17122e045bd81d10056) (ReplayFast.packedGroup 6 0x16c0bc85e90fba0bec3118325158a132c0a980ed00560c0400182d904ee02cc08d80cd027a11740f780ad098a30f42058029095212fc1928ac5071a1d9c18c83d50081019602d87dd043601d4311806480ef056412581c1026d01ae129816280cb019c1e3406387a60dbc26583251589016e3ee813a8057034c534821115a1006e45787a70ec622a430688a2802f07741928347043601d4001806703ae067c00b801b09b22f2411684a7068609ac13b8149028204d41618bb905d5005e0ee87dd068e086c03a806703ae067c43d832500a6012c02d821b00ea0bec0018015117611041c484110a0a0ba417083cb065605ec17d822300560cf4011801701c9016e00182e5006a01661c4822d009305045dc401b843601d417d8441044a006a020c24b0db21bb438187070d3e0bbc272834e807f1b3434488370e0900ae15b80650679006605b841080230bec06b808e800f0a9448a4005917a2a92001c003031e0012001c007173e000c0ed8051002200ac00c8067003200fc0648c2280230044003800303b601445cf83988023001c5cf800303b6014400c804b021601040088626808300645f7860700ce01041f6403f803208bc61181410175009e00682390cf20a8435a40078606001a006c69d0dae1c1438680a90d7d002e34e86d70e0a035438640078006009c0ed8101004e11fc013800303b6014401980070032029402980150092002c10d805909462f2c001803f077200141908325085a00343e3821115662abc00e8ab080b30c9426c400b85fe002c12580588093012428e825680b31e6c16b82cb10f221442768048807f2a441088b34804f009c001801903b603d401f822f18460524020c22b07120c6c12e8718807f119c02d40338c0e01ca016c04509a500ae0138626800700640088002804f0064008c1d50461002e005801080070c0c0014007800e083c1068aaa8007000c09d401b805a115a00ac0c504960882007c77116e62db452b8b6f15ae007c0498014800f2a7c1088b68800700140c78051013e0d1c0288095000e0064037833b0006068c0d0825f01860082001c33b068e0144003801b0116001401c8327000610f4013800f1711009e0fc8a5116962d1402c8b428007022c00d8051000a0d1c19d80070072018c1a2807100de11fc5e2809b035e064400183eb03d2030c21c844509660ccc013803300ae12441368bf702ee206403b802b00f213040408187082617fc2fd85570c06113c2448041007e2b7c56e800915b5018e5b08a5316ce2da45af8b5d00b300241d6402181b6104428e85230891001e00d8005000e0082006c00d170500860358004800f063c5e2802108fe01fc5fb821b011600640d780510af6067c0cd8067013615245f0802b00c601645e78133087211141a283b7000e297452c8a5314b6104c06284c1030e17fc2fd85d30c060db422783c30f4d001e031847f000e0314260807d030e2e140408279094e2b84074871681032e1428c8b8b10d61c5c27c8299109901f62ff86010aae162c000825100db0a64422400780c611fc5b08b6716ca104c036849904f2001c00f809716ba0c7c2878b6280db2d9428c8b6b09f222c2031c471029d00ae23f8b8114be2e245b48b95018a13040c480e900562b8a024c4a70a25006e024847f00c6006c5e280f48037018c024847f041e07d404f809b178a01b40028bc5013e026c04a806300920644001805f07d6030c0f48445013a12441a28519003501e60a380e90bad01de23f8819018a092411c877110260a843fd406d887a2d5c252847305fe01b4082879a80db0b5c165887917a22142031c00500c601ae30a809e80c7001430a8049000a006404d8549177a063c0cf806317c2019e01a88e31795018e02f834500b207bc2228517003501660f2801903c1012600280218042063a021cb4f167613145a8402180a209c200dc06305a60b443d5400580862fbc002400b85a6133a002c043003601fc0458005001601c404d858d17ee0d1c19d8345000a00842b0804914922c4458c8b0f162e073c03380b300b2007c00a8b0d063e143c58a4067962e2c3c0338b12809300842b08005041e2c8c5268b2b163e2ca40e7806b0166016400f8121002a1eb458e83e7009101ae5948b1f164a019e1d980c080c721bc16b879880b30084568820f159d012618f8b2680370014033802100da083c5918a4d01262cac2b081cf00f1004634a82d70dc500160218bef0016010c00c80050c0e01240058043000a004410780210436006c5918af306420cec58e8b1f003b0d34031401b8086002c002860700e60d2406c8141021203fa002c011041e002c010804305f60064017800500fe026402883211866007402f80b500362c8c58e807700fa2c7c1a685610fbe09046248864803b010c0028011041e07d4005802100322c0c5f084ab020500160178011041e002c010804305f6006402c805f0b7a088c112801b000a01ac0cf8b9f003a2c8c2b08b0b05fe0f3436f887504f60d8c12e862f10c900760218019003a0a0202cc011041e07d40058021008600645818059033e016c14983ed045a01cc0a083490211016e2918035087e24541f484d28023019c23f8010809301fc04c8049119208bc00d810f0a3e016a008c02100222bb40338b1b1622010c10d8b1908e2104c0dc84230862))) (q (q (ReplayFast.packedGroup 6 0x1e3c06a8806802b000c162824b04721a4436186b701aa1af2009c013018e2b1a009c1f704222d5a008c00700060b8c004807300ba0184001800700220004004859103ba05e40ed812704c205cc07180350b0e2f5c2324011800600240008591000e0b9416c82e303ba01cc0ed827500260d1c0d68be3030a001c0b98001000e05e4008800d046e208a008c0010496009c3b8400f801e00fc11b88290ffe20dc39d400f849608e435e8679106e1ad2004cc49000f0004313860917f20004313809500de18240ed800f0006002413a8183000e0d1c00881a10346311c12f8021067e0a8a008c00900021824313806f0306000c005804d03b60d1c082809b001e300c13a806900720c9c19d8345022e0a8c12b801a801f000408280010c12000c00481db024e189c1a382750306001c175809b0586147427a84f109ee134c208842b0346000430480030012002c0c180690c4e01bc193804d068a2b5400d40078002189c3048bf9000e0004001805f05c207a2003c0010c4e1824001800717f2064c02f810d07d601b40f4840b056a077400581db01c6068414480a7068a04441bd40078002189c3048bf9000218240ed800107d61014001806d1206001c31381ad007202ac01b809d02e205dc193839300060004304800b00ca0162004c00103ba1822003c001025e189a000cbef001200040b980108003000c00082e300210006001800100220054003861518920b640438054800f005c00a8011000e003c00cc3d306de0734012400f8032005c00383d30022077c0008003006a11e42c982e502f20dbc0e6800e8033005c5e38010802f017c0398c490021005600880151766001c000818f002d003e018800f0b1e000c162868f00f6177c2d082d9059e1f2c12586a6802f11fc1e985c50522073c00b40158006005400882e30b79005e23980930d5d00565de80118022001c23f40118002107c00a807f008e086c03a805f0022013c04d40158002107c03f888d0002107c00c8007043601d417d8023179e0a9400a81a5002e300c001809f0696141c0c780a3005212f419283791589005e20f8003054a2f3c60181df00d204340518017022a045a00bc003058a00ac12482450f921dfc3e982b3002d00ae00182c500560904439879b10ee1d5430688748057000c162802a802b000420f807f0032000c01182a5045e2f3c00382fb0066027c1a5802f0a0e0052019c003179e0434099840517ba063c034841f1806026c08b83450066129c288403380060b1414b81cb0ee200ae02080168047006417080028033000420f807f0006006401182eb00e2013c24a402382e201fc01140198002107c03f80030032223417540198002107c03f888d00060ae40f282b5043601d417d8019005600a4112828e8033001c00181e5056e0ae410d80750032011405e83ef09a50066000841f00fe086c03a82fb00060b1401a84df052e00cc01e80570822063c0bb80b700320dbc00b8069068a0cec1d9877100831cb43f787830c1a1fd2019c21b00ea0bec014822f005610a40d540318cee092c3964019836200c40e5401788c61f5200ac03d0355003e356824b0fe1001e001800705ca0b6419e8083001e0e3a003c4410002086c03a82fb0006005417084550a0a0cf40038013063600a401e802b03550056007838f044e000403f84cc801f089423e8388801709cc0ee400197de0004004c21b00ea019c116814117722f8409d400180060054171801502e6005410d807500ce0004024822e8003010400b8003002a000462485bd05b205e4172819d033e074c5e7821b00ea18bc1a5832707a22f5c1ed8019187900061c9819d033e005c0e98003002a0b645e78179189216f413a82e504ce09cc17e8041035e086c03a82c5063e0d2c1e883db187a00641d184c109a6011421c800f00020844004814714ca02440054009811a002c03c80f6800300045618a431592016c53b4001800228fc51a8a3d1476051c20a8181090a0c2c21085ee80030024074801f055a16742ab8001125e024c55e400994e629d45388a6f14da1054004400f8f26003c1088419154628dc5548aa1154a00260048096803306740cf821b00ea0ddc1ba828903ce104200ac041002e086c03a800304e6019c13a80a500320ba404081d3045e0ea40198141029a005419280fa802b0c9426c8381002a01f2040c081027501f63c9808b042201f2045caa709862aa2040c081068a2fe2040c019002e086c03a800303b6067c273804104ea144200dc003058a0e4c04087710035020600182c5018a092403c87530e261d5c134848c80db0adc09582ea80330064028813a80330064001801703b6088c0ce819f043601d4033806d027501f65bb8b7480db099c139821b00ea0bec37e80cf092a0bac0f281e308220a2405b80be80cb0194124807904b10196435806d0ec5016e074818880b31dc425640198006005c0ed819d043601d403382930512099c139813b03b6067c10d807505f601c404d809505d602fc0f2801880830104001821b00ea0b94033805880830d1c5fc813a805712ec25c84108047086c03a82fb03c60adc06b8022802f077402d8017035e0194020802589820dbc1e982fd00060c9426c8ac504ee00ac07682ad0b3615fc2fe80250ac2061a020c1d7002e01940ad836f07a60774029819d033e) (ReplayFast.packedGroup 4 0xa840018005000203d416c82e302f200440c2801700261dc400a800d03f208dc0218b3f003a2cf200dc0050006000407a8011001205e40c28053002e075c0c8800f0036124c03b829e8037000c002800101ea0b641718179002e004400d8b770029006e10581f916022bd42628b04801f000c002800101ea0b6417181790022061400580170076001c00780d105420a2c5cb8597002600342b7816101e5005e001801705ca005c008800108aa189a00bc0170036004404481d4803708c400bc3b50896001400080110b22012c07a800305c60b640bc80150726004c0da81990249004e002800101ea00442c8817900a6002c0c2839b0ece092c37a4011989200140008051101d00262de805f05be07a2002c00508fe004c0048011000a022425184968027002400880050112114c016401184620012004c27f0009001e44d8008800b001c00182e3000e000c1728004801718cc12582390cf1002636682370ffd001600080090006001c16c859102f2049c005817303ba09840718077002a07e4108818503b6068c0d0827500221194002831d08e2021400680931465002e00480010b22001c0ed800305b2149c01c8179001606bc008832707260054225821103f2004c5358a9714662a64209801f012d005600182c5002a003411b88291062)) (q (ReplayFast.packedGroup 3 0xe00b847f00120004003800501ea005c0018019064a06d2004c005000e000407a8623002201cc03080030012014c00580170112046c0068275114a134c016851d0891003600b8005001a01ac076829e800f005c0088001006a001c23c8590800f00d400b847b000e0014000800305ca03d2003c01708fe001a006c00d168207cc585400d84161e82004c5bd00be0b6c0f44007800a000407a8011030a014c00580170006002400681d304ea099c146800705420c9403e400d800a005c031400980220004002832101ea014c00180090036074c13a8267051a0014001800101ea0b8c008807300c206140058007001e) (ReplayFast.packedGroup 0 0x10022005c001847f0b21)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17632 : (runProg 6 (evenMask 217) (s17632,get4 s17632 0) p17632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h86 h88 h90 h92 h98 h100 h102 h104 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s17632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5442,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1084 22),(R Z6632 u104 104),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R u49 Z2518 49),Z3800⟩,⟨⟨(R u79 Z335 79),(R (R Z5819 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 Z1340 90) u92 92),Z6909,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,Z2912,Z4743⟩,⟨⟨(R u15 Z619 15),Z6036,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1629,(R Z7199 u116 116),Z1629,Z1629⟩,Z3201,Z4895⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6260,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2135 u97 97),(R Z7716 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3495,(R (R Z5066 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5490 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,Z6688,Z1155,Z1155⟩,(R u49 Z2597 49),Z3874⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5843 u42 42) u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1404,(R Z6973 u92 92),Z1404,Z1404⟩,Z2992,Z4767⟩,⟨⟨Z690,Z6088,Z690,Z690⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R Z7275 u104 104) u116 116),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R u127 Z3255 127),Z4922⟩,⟨⟨Z951,(R Z6338 u116 116),Z951,Z951⟩,(R u100 Z2288 100),Z3589,(R (R Z5172 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5627,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z6729,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,(R u113 Z2733 113),Z4037⟩,⟨⟨Z459,Z5867,Z459,Z459⟩,⟨Z1497,(R Z7020 u104 104),Z1497,Z1497⟩,Z3071,Z4811⟩,⟨⟨(R u79 Z744 79),Z6152,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),(R Z7432 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3318,Z4980⟩,⟨⟨(R u24 Z982 24),(R Z6480 u92 92),(R u24 Z982 24),(R u24 Z982 24)⟩,Z2358,Z3665,Z5221⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1271 90),Z6838,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u127 Z2840 127),Z4534⟩,⟨⟨(R u79 Z555 79),Z5994,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),(R Z7125 u116 116),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u63 Z3127 63),Z4857⟩,⟨⟨(R u15 Z763 15),(R Z6206 u104 104),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2038,(R (R Z7636 u92 92) u104 104),Z2038,Z2038⟩,Z3412,(R (R Z5038 u42 42) u106 106)⟩,⟨⟨(R u22 Z1025 22),Z6584,(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u127 (R u79 Z2446 79) 127),Z3759,(R (R Z5293 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R (R Z6644 u104 104) u116 116),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,(R u113 Z2533 113),Z3830⟩,⟨⟨(R u79 Z346 79),Z5825,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,Z6913,Z1364,Z1364⟩,(R u49 Z2932 49),Z4748⟩,⟨⟨(R u79 Z645 79),Z6044,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7235 u92 92) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3220,Z4900⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6276,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2204,(R Z7730 u116 116),Z2204,Z2204⟩,Z3536,Z5094⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5503,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R Z6702 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2635 113),Z3881⟩,⟨⟨(R u1 Z414 1),(R (R Z5847 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R (R Z6979 u92 92) u116 116),Z1414,Z1414⟩,Z3018,Z4773⟩,⟨⟨Z702,Z6096,Z702,Z702⟩,⟨Z1871,Z7288,Z1871,Z1871⟩,(R u127 Z3260 127),Z4931⟩,⟨⟨Z965,(R Z6424 u104 104),Z965,Z965⟩,Z2301,Z3613,(R (R Z5176 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5647,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z6753,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,Z2750,Z4110⟩,⟨⟨(R u90 Z491 90),Z5922,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1504,(R Z7035 u116 116),Z1504,Z1504⟩,Z3089,Z4830⟩,⟨⟨(R u79 Z748 79),Z6168,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),Z7440,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3326,(R (R Z4995 u42 42) u106 106)⟩,⟨⟨Z986,(R Z6492 u92 92),Z986,Z986⟩,(R u102 Z2382 102),Z3684,Z5247⟩⟩,⟨⟨⟨Z247,(R (R Z5734 u42 42) u106 106),Z247,Z247⟩,⟨(R u90 Z1320 90),Z6884,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u127 Z2852 127),Z4634⟩,⟨⟨Z579,(R Z6002 u104 104),Z579,Z579⟩,⟨(R u90 Z1545 90),(R Z7170 u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u127 Z3152 127),Z4879⟩,⟨⟨(R u15 Z768 15),(R Z6222 u116 116),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7641 u92 92),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z3420,Z5044⟩,⟨⟨(R Z1070 u86 86),Z6594,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2468,Z3763,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5461,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z6656,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3848⟩,⟨⟨(R u24 Z369 24),Z5832,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1390 u92 92),Z6921,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2952 113),Z4753⟩,⟨⟨(R u79 Z657 79),Z6066,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1785,(R Z7241 u104 104),Z1785,Z1785⟩,(R Z3224 u128 128),Z4906⟩,⟨⟨Z917,Z6288,Z917,Z917⟩,Z2240,Z3561,Z5100⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5507,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z6714,Z1181,Z1181⟩,(R Z2670 u36 36),Z3978⟩,⟨⟨(R u65 Z440 65),(R (R Z5851 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z6984,Z1452,Z1452⟩,(R u127 Z3045 127),Z4782⟩,⟨⟨Z716,Z6108,Z716,Z716⟩,⟨(R Z1896 u38 38),(R (R Z7340 u92 92) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3267 63),Z4954⟩,⟨⟨(R u24 Z971 24),Z6444,(R u24 Z971 24),(R u24 Z971 24)⟩,Z2342,Z3620,Z5191⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5660,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1207 24),Z6782,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2781,Z4194⟩,⟨⟨(R u15 Z518 15),Z5962,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1514 22),Z7051,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R (R Z3118 u116 116) u128 128),Z4837⟩,⟨⟨(R u79 Z753 79),Z6176,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1984,Z7460,Z1984,Z1984⟩,Z3352,Z5007⟩,⟨⟨Z990,Z6512,Z990,Z990⟩,(R Z2397 u106 106),Z3692,Z5262⟩⟩,⟨⟨⟨(R u102 Z288 102),Z5743,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1324 90),(R Z6894 u104 104),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u24 Z2875 24),Z4698⟩,⟨⟨Z588,Z6016,Z588,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7185 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3163 127),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨(R u79 Z789 79),Z6232,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2096,(R (R (R Z7670 u92 92) u104 104) u116 116),Z2096,Z2096⟩,Z3452,Z5050⟩,⟨⟨Z1075,Z6608,Z1075,Z1075⟩,Z2479,Z3771,Z5307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5485,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1096 22),Z6672,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u49 Z2546 49),Z3863⟩,⟨⟨Z390,(R (R Z5838 u42 42) u106 106),Z390,Z390⟩,⟨Z1400,(R Z6939 u104 104),Z1400,Z1400⟩,Z2965,(R (R Z4761 u42 42) u106 106)⟩,⟨⟨Z671,(R Z6074 u104 104),Z671,Z671⟩,⟨(R u100 Z1796 100),(R Z7245 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z3229 u128 128),Z4917⟩,⟨⟨Z941,Z6314,Z941,Z941⟩,Z2252,Z3581,(R (R Z5141 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5601 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z6720,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,Z2700,Z4003⟩,⟨⟨(R u65 Z449 65),Z5859,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,(R Z6989 u116 116),Z1482,Z1482⟩,(R u127 Z3057 127),Z4802⟩,⟨⟨Z721,Z6136,Z721,Z721⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z7423 u92 92),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,(R u63 Z3271 63),Z4962⟩,⟨⟨(R u24 Z977 24),(R (R Z6468 u92 92) u104 104),(R u24 Z977 24),(R u24 Z977 24)⟩,Z2347,Z3649,Z5214⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5688 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1264 90),(R Z6832 u104 104),(R u90 Z1264 90),(R u90 Z1264 90)⟩,Z2806,Z4458⟩,⟨⟨(R u79 Z543 79),Z5970,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1527 90),(R Z7117 u92 92),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),Z4847⟩,⟨⟨Z758,Z6198,Z758,Z758⟩,⟨(R Z2024 u104 104),Z7584,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3359,(R (R Z5029 u42 42) u106 106)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z6532,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u63 (R u15 Z2420 15) 63),Z3719,Z5266⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5751,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1334 90),Z6902,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),Z4736⟩,⟨⟨Z613,Z6024,Z613,Z613⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7193,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3194,(R (R Z4887 u42 42) u106 106)⟩,⟨⟨(R u79 Z794 79),(R Z6246 u92 92),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2125,(R Z7687 u92 92),Z2125,Z2125⟩,Z3465,Z5054⟩,⟨⟨(R u24 (R u22 Z1080 22) 24),(R Z6620 u116 116),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,(R (R Z2505 u104 104) u128 128),Z3794,Z5431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5446,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1085 22),(R Z6636 u104 104),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u49 Z2524 49),Z3813⟩,⟨⟨(R u79 Z340 79),(R (R Z5820 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z6910 u104 104),Z1343,Z1343⟩,(R u49 Z2920 49),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨(R u15 Z620 15),Z6038,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z7200,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,Z3203,Z4896⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6266 u104 104),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2189,Z7725,Z2189,Z2189⟩,Z3498,Z5070⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5491 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z6692 u116 116),Z1167,Z1167⟩,(R u49 Z2598 49),Z3875⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5844 u42 42) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1411,(R Z6974 u92 92),Z1411,Z1411⟩,(R u90 Z2995 90),Z4769⟩,⟨⟨Z691,(R Z6090 u116 116),Z691,Z691⟩,⟨(R u100 Z1853 100),(R Z7276 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u127 Z3257 127),Z4924⟩,⟨⟨Z952,(R Z6340 u116 116),Z952,Z952⟩,(R Z2291 u106 106),Z3591,(R (R Z5173 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5629,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z6730,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,(R u113 Z2739 113),Z4038⟩,⟨⟨Z460,Z5869,Z460,Z460⟩,⟨Z1499,(R Z7021 u104 104),Z1499,Z1499⟩,Z3085,Z4812⟩,⟨⟨(R u79 Z745 79),Z6156,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u98 Z1967 98) 102),Z7435,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,Z3319,Z4986⟩,⟨⟨(R u24 Z983 24),(R (R Z6484 u92 92) u116 116),(R u24 Z983 24),(R u24 Z983 24)⟩,Z2364,Z3666,Z5236⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5725 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R (R Z6866 u104 104) u116 116),Z1273,Z1273⟩,(R u127 Z2841 127),Z4538⟩,⟨⟨(R u79 Z557 79),Z5996,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),Z7126,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u63 Z3128 63),Z4858⟩,⟨⟨(R u15 Z764 15),(R Z6208 u104 104),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2039,(R Z7638 u92 92),Z2039,Z2039⟩,Z3413,(R (R Z5039 u42 42) u106 106)⟩,⟨⟨Z1063,Z6588,Z1063,Z1063⟩,(R u127 (R u79 Z2447 79) 127),Z3760,(R (R Z5294 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5456,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z6646 u104 104),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,(R u113 Z2534 113),Z3831⟩,⟨⟨Z353,Z5828,Z353,Z353⟩,⟨Z1366,(R Z6914 u116 116),Z1366,Z1366⟩,(R u113 Z2940 113),Z4749⟩,⟨⟨(R u79 Z646 79),Z6052,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7236 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3221,Z4901⟩,⟨⟨Z864,Z6280,Z864,Z864⟩,⟨Z2212,(R Z7731 u116 116),Z2212,Z2212⟩,Z3551,(R (R Z5095 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5504,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R Z6704 u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2636 113),Z3882⟩,⟨⟨(R u1 Z415 1),(R (R Z5848 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1415 u26 26),(R Z6980 u92 92),(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u63 Z3024 63),Z4776⟩,⟨⟨Z705,Z6100,Z705,Z705⟩,⟨Z1886,(R Z7290 u116 116),Z1886,Z1886⟩,(R u127 Z3261 127),Z4933⟩,⟨⟨Z967,Z6428,Z967,Z967⟩,Z2302,Z3615,(R (R Z5177 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5650,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z6761 u116 116),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,Z2753,Z4130⟩,⟨⟨(R u90 Z497 90),Z5954,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u22 Z1508 22),Z7036,(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z3091,Z4834⟩,⟨⟨(R u79 Z750 79),Z6170,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7441 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3327,Z4997⟩,⟨⟨(R u24 Z987 24),Z6500,(R u24 Z987 24),(R u24 Z987 24)⟩,(R u102 Z2388 102),Z3686,Z5255⟩⟩,⟨⟨⟨(R u22 Z261 22),(R (R Z5735 u42 42) u106 106),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1321 90),Z6886,(R u90 Z1321 90),(R u90 Z1321 90)⟩,Z2859,Z4637⟩,⟨⟨Z580,(R Z6004 u104 104),Z580,Z580⟩,⟨(R Z1550 u86 86),(R Z7176 u92 92),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u127 Z3153 127),Z4880⟩,⟨⟨(R u79 Z786 79),(R Z6224 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7642 u92 92),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3432,Z5047⟩,⟨⟨(R Z1071 u86 86),Z6596,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2469,Z3764,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1093 22),Z6660,(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R u49 Z2542 49),Z3854⟩,⟨⟨(R u24 Z372 24),Z5833,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1392 u92 92),(R Z6934 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2955 113),Z4755⟩,⟨⟨(R u79 Z658 79),Z6068,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),Z7242,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3225 u128 128),Z4910⟩,⟨⟨Z935,Z6290,Z935,Z935⟩,Z2242,Z3572,(R (R Z5120 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z6716,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,(R Z2671 u36 36),Z3982⟩,⟨⟨(R u65 Z441 65),Z5853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R Z6985 u104 104),Z1471,Z1471⟩,(R u127 Z3049 127),Z4783⟩,⟨⟨Z718,Z6112,Z718,Z718⟩,⟨(R u102 Z1906 102),Z7349,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z3268 63),Z4955⟩,⟨⟨Z973,(R Z6452 u92 92),Z973,Z973⟩,Z2343,Z3642,Z5209⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5661,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1235,(R Z6818 u92 92),Z1235,Z1235⟩,(R u102 Z2782 102),Z4210⟩,⟨⟨(R u15 Z519 15),Z5964,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1515 22),Z7080,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),Z4841⟩,⟨⟨(R u79 Z754 79),(R Z6188 u92 92),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1990,(R Z7472 u104 104),Z1990,Z1990⟩,Z3353,Z5008⟩,⟨⟨Z999,Z6520,Z999,Z999⟩,Z2401,Z3694,Z5263⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z5744,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1331 90),(R Z6898 u116 116),(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u24 Z2878 24),Z4710⟩,⟨⟨Z590,(R Z6018 u116 116),Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7186,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3164 127),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨(R u79 Z790 79),Z6234,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2102,(R (R Z7671 u92 92) u104 104),Z2102,Z2102⟩,Z3456,Z5051⟩,⟨⟨(R u24 (R u22 Z1077 22) 24),Z6612,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,(R (R Z2501 u104 104) u128 128),Z3773,Z5308⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z5486,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1129,Z6676,Z1129,Z1129⟩,(R u49 Z2548 49),Z3866⟩,⟨⟨(R Z400 u88 88),(R (R Z5839 u42 42) u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1401,(R Z6943 u116 116),Z1401,Z1401⟩,Z2976,Z4764⟩,⟨⟨Z676,(R Z6076 u104 104),Z676,Z676⟩,⟨(R u100 Z1799 100),Z7246,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3247 63),Z4918⟩,⟨⟨Z948,Z6316,Z948,Z948⟩,Z2261,Z3585,Z5145⟩⟩,⟨⟨⟨Z141,Z5603,Z141,Z141⟩,⟨(R u24 Z1190 24),Z6722,(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u49 Z2706 49),Z4006⟩,⟨⟨(R u65 Z450 65),Z5860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z6990,Z1494,Z1494⟩,(R u127 Z3062 127),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨(R u15 Z741 15),Z6140,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z7425 u92 92),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u63 Z3272 63),Z4963⟩,⟨⟨Z979,(R Z6472 u92 92),Z979,Z979⟩,Z2348,Z3651,(R (R Z5215 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5689 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1265 90),Z6835,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u63 Z2814 63),Z4470⟩,⟨⟨(R u79 Z544 79),Z5980,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1529,Z7119,Z1529,Z1529⟩,Z3124,Z4851⟩,⟨⟨(R u15 Z759 15),Z6200,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2027 u104 104),Z7586,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3375,Z5033⟩,⟨⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z6572,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,(R u63 (R u15 Z2421 15) 63),Z3746,Z5267⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5752,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z6905 u92 92),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,(R (R (R Z2909 u88 88) u104 104) u128 128),Z4738⟩,⟨⟨(R Z614 u92 92),Z6028,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7194,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3195,(R (R Z4888 u42 42) u106 106)⟩,⟨⟨Z810,(R Z6248 u92 92),Z810,Z810⟩,⟨(R (R Z2130 u97 97) u106 106),Z7703,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3488,Z5056⟩,⟨⟨(R u22 Z1081 22),Z6622,(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u49 Z2509 49),Z3795,Z5432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5450,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1086 22),(R Z6640 u104 104),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u113 Z2530 113),Z3823⟩,⟨⟨(R u79 Z341 79),(R (R Z5821 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1349,Z6911,Z1349,Z1349⟩,(R u49 Z2921 49),Z4745⟩,⟨⟨(R u15 Z621 15),Z6040,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1656 u88 88) u128 128),Z7201,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,Z3212,Z4898⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6268 u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2191,(R Z7727 u116 116),Z2191,Z2191⟩,Z3505,Z5089⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5492 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1168,Z6696,Z1168,Z1168⟩,(R u49 Z2610 49),Z3879⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5845 u42 42) u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1412,(R (R Z6975 u92 92) u104 104),Z1412,Z1412⟩,(R u90 Z2998 90),Z4771⟩,⟨⟨Z695,(R Z6092 u116 116),Z695,Z695⟩,⟨(R u100 (R u98 Z1859 98) 100),Z7281,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,(R u127 Z3258 127),Z4926⟩,⟨⟨Z960,Z6342,Z960,Z960⟩,Z2295,Z3595,(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5635 u42 42) u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z6748,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,(R u113 Z2744 113),Z4039⟩,⟨⟨(R Z480 u26 26),Z5870,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1500,Z7029,Z1500,Z1500⟩,Z3086,Z4826⟩,⟨⟨(R u79 Z746 79),(R Z6160 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u98 Z1968 98) 102),Z7436,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,Z3320,Z4988⟩,⟨⟨Z984,(R Z6486 u92 92),Z984,Z984⟩,(R (R Z2374 u38 38) u42 42),Z3668,Z5244⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5729,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,(R Z6867 u104 104),Z1274,Z1274⟩,(R u127 Z2847 127),Z4542⟩,⟨⟨Z562,Z5998,Z562,Z562⟩,⟨(R u90 Z1539 90),(R (R Z7155 u104 104) u116 116),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u63 Z3140 63),(R (R Z4876 u42 42) u106 106)⟩,⟨⟨(R u15 Z765 15),Z6216,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2040,(R Z7639 u92 92),Z2040,Z2040⟩,Z3417,(R (R Z5040 u42 42) u106 106)⟩,⟨⟨Z1064,(R Z6590 u116 116),Z1064,Z1064⟩,Z2454,Z3761,(R (R Z5295 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5457 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z6648 u104 104),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,(R u113 Z2536 113),Z3842⟩,⟨⟨(R u24 Z365 24),Z5829,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1388 u92 92),Z6915,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2943 113),Z4750⟩,⟨⟨(R u79 Z647 79),(R Z6056 u92 92),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7239,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3222,Z4902⟩,⟨⟨(R Z888 u26 26),(R Z6282 u116 116),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2237,Z7732,Z2237,Z2237⟩,Z3553,Z5098⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),(R Z6708 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2645 u116 116),Z3885⟩,⟨⟨(R u65 Z434 65),(R (R Z5849 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1420 u26 26),(R Z6981 u92 92),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u63 Z3025 63),Z4780⟩,⟨⟨Z708,Z6104,Z708,Z708⟩,⟨(R Z1893 u38 38),Z7292,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R u127 Z3263 127) u128 128),Z4934⟩,⟨⟨Z969,Z6436,Z969,Z969⟩,Z2303,Z3618,Z5187⟩⟩,⟨⟨⟨Z184,Z5651,Z184,Z184⟩,⟨(R u24 Z1201 24),Z6762,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u22 Z2768 22),Z4146⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z5956,(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u22 Z1509 22),Z7038,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z3094,Z4835⟩,⟨⟨(R u79 Z751 79),Z6172,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z7442,Z1978,Z1978⟩,Z3328,Z5000⟩,⟨⟨(R u24 Z988 24),Z6504,(R u24 Z988 24),(R u24 Z988 24)⟩,(R u102 Z2389 102),Z3689,Z5260⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5736 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1322 90),Z6892,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2871,Z4638⟩,⟨⟨Z581,Z6008,Z581,Z581⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7177,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3154 127),Z4881⟩,⟨⟨(R u79 Z787 79),Z6226,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7658 u92 92),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3434,Z5048⟩,⟨⟨(R Z1072 u86 86),Z6600,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2477,Z3765,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1094 22),(R Z6664 u116 116),(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R u49 Z2543 49),Z3860⟩,⟨⟨Z375,Z5835,Z375,Z375⟩,⟨Z1393,Z6935,Z1393,Z1393⟩,(R u113 Z2958 113),Z4757⟩,⟨⟨(R u79 Z659 79),Z6070,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),Z7243,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3226 u128 128),(R (R Z4914 u42 42) u106 106)⟩,⟨⟨Z939,Z6292,Z939,Z939⟩,Z2248,Z3575,Z5124⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z6718,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,(R Z2672 u36 36),Z4001⟩,⟨⟨(R u65 Z446 65),Z5855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,Z6987,Z1478,Z1478⟩,(R u127 Z3051 127),Z4800⟩,⟨⟨Z719,Z6120,Z719,Z719⟩,⟨(R Z1923 u97 97),Z7351,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3269 63),Z4958⟩,⟨⟨(R u24 Z975 24),(R Z6460 u92 92),(R u24 Z975 24),(R u24 Z975 24)⟩,Z2344,Z3644,Z5210⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5662,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1259 u26 26),(R (R Z6826 u92 92) u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u102 Z2793 102),Z4242⟩,⟨⟨(R u15 Z531 15),Z5966,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,(R Z7107 u92 92),Z1516,Z1516⟩,(R (R Z3120 u92 92) u128 128),Z4845⟩,⟨⟨(R u79 Z755 79),Z6190,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,Z7481,Z2001,Z2001⟩,Z3355,Z5009⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z6524 u116 116),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R u63 (R u15 Z2411 15) 63),Z3696,Z5264⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5747,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1332 90),Z6899,(R u90 Z1332 90),(R u90 Z1332 90)⟩,Z2880,Z4733⟩,⟨⟨Z606,(R Z6020 u116 116),Z606,Z606⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7190 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3165 127),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨(R u79 Z792 79),Z6242,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2121,(R Z7680 u92 92),Z2121,Z2121⟩,Z3458,Z5052⟩,⟨⟨(R u24 (R u22 Z1078 22) 24),Z6616,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,(R Z2502 u104 104),Z3774,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5487,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1130 24),(R Z6680 u116 116),(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u49 Z2550 49),Z3868⟩,⟨⟨(R Z401 u104 104),(R (R Z5840 u42 42) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1402,Z6944,Z1402,Z1402⟩,(R (R Z2989 u26 26) u42 42),Z4765⟩,⟨⟨Z688,Z6080,Z688,Z688⟩,⟨(R Z1817 u97 97),Z7263,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z3253 127),Z4919⟩,⟨⟨Z949,Z6318,Z949,Z949⟩,(R u100 Z2273 100),Z3586,Z5146⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5605,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1191 24),Z6723,(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u49 Z2719 49),Z4018⟩,⟨⟨(R u65 Z452 65),Z5863,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R Z7002 u104 104),Z1495,Z1495⟩,(R u127 Z3063 127),Z4809⟩,⟨⟨(R u79 Z742 79),(R Z6144 u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1958 102),(R Z7426 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3274 63),Z4964⟩,⟨⟨Z980,(R Z6474 u92 92),Z980,Z980⟩,Z2351,Z3661,Z5218⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5702,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1267 90),(R Z6836 u116 116),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u127 Z2834 127),Z4502⟩,⟨⟨(R u79 Z550 79),(R Z5984 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,Z7120,Z1530,Z1530⟩,(R u63 Z3125 63),(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R u15 Z760 15),Z6202,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2028 u104 104),(R Z7634 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3380,(R (R Z5036 u42 42) u106 106)⟩,⟨⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z6576 u104 104),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,(R u127 (R u79 Z2437 79) 127),Z3756,(R (R Z5285 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z5817 u42 42) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z6906,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),Z4739⟩,⟨⟨(R Z616 u92 92),Z6032,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1606,(R Z7195 u104 104),Z1606,Z1606⟩,Z3196,Z4890⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6250,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7710,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3489,Z5058⟩,⟨⟨(R u22 Z1082 22),Z6624,(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u49 Z2510 49),Z3797,Z5439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5451,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R (R Z6642 u104 104) u116 116),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,(R u113 Z2531 113),Z3829⟩,⟨⟨(R u79 Z343 79),(R (R Z5822 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,Z6912,Z1356,Z1356⟩,(R u49 Z2930 49),Z4747⟩,⟨⟨(R u15 Z622 15),Z6042,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R Z7227 u92 92),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,Z3213,Z4899⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6272,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2203,Z7728,Z2203,Z2203⟩,Z3506,Z5091⟩⟩,⟨⟨⟨Z88,(R (R Z5493 u42 42) u106 106),Z88,Z88⟩,⟨Z1171,Z6700,Z1171,Z1171⟩,(R u113 Z2633 113),Z3880⟩,⟨⟨Z406,(R (R Z5846 u42 42) u106 106),Z406,Z406⟩,⟨Z1413,(R Z6977 u92 92),Z1413,Z1413⟩,(R u90 Z3004 90),Z4772⟩,⟨⟨Z697,Z6094,Z697,Z697⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7285,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u127 Z3259 127),(R (R Z4930 u42 42) u106 106)⟩,⟨⟨Z964,Z6416,Z964,Z964⟩,Z2300,Z3596,(R (R Z5175 u42 42) u106 106)⟩⟩,⟨⟨⟨Z173,(R (R Z5636 u42 42) u106 106),Z173,Z173⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z6752 u92 92),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,(R u113 Z2745 113),(R (R Z4094 u42 42) u106 106)⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5872,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u22 Z1502 22),(R Z7034 u116 116),(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z3087,Z4827⟩,⟨⟨(R u79 Z747 79),Z6164,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z7437 u104 104),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3321,Z4989⟩,⟨⟨Z985,(R Z6488 u92 92),Z985,Z985⟩,(R u102 Z2376 102),Z3680,Z5245⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5733 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1319 90),(R Z6881 u116 116),(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u127 Z2850 127),Z4550⟩,⟨⟨Z565,Z6000,Z565,Z565⟩,⟨Z1542,(R Z7156 u104 104),Z1542,Z1542⟩,(R u127 Z3151 127),Z4878⟩,⟨⟨(R u15 Z767 15),Z6220,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2050,(R (R Z7640 u92 92) u116 116),Z2050,Z2050⟩,Z3418,(R (R Z5041 u42 42) u106 106)⟩,⟨⟨Z1065,(R Z6592 u116 116),Z1065,Z1065⟩,Z2465,Z3762,(R (R Z5296 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R Z6652 u104 104),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,(R u113 Z2538 113),Z3847⟩,⟨⟨Z366,Z5831,Z366,Z366⟩,⟨(R Z1389 u92 92),Z6916,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2946 113),Z4751⟩,⟨⟨(R u79 Z656 79),Z6060,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z7240,Z1765,Z1765⟩,Z3223,Z4903⟩,⟨⟨(R (R (R Z913 u66 66) u86 86) u114 114),Z6286,(R (R (R Z913 u66 66) u86 86) u114 114),(R (R (R Z913 u66 66) u86 86) u114 114)⟩,⟨Z2238,(R Z7852 u116 116),Z2238,Z2238⟩,Z3560,Z5099⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),Z6712,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2668 u36 36),Z3886⟩,⟨⟨(R u65 Z437 65),(R (R Z5850 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z6983,Z1447,Z1447⟩,(R u63 Z3037 63),Z4781⟩,⟨⟨Z714,Z6106,Z714,Z714⟩,⟨(R Z1894 u38 38),Z7296,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3265 63),Z4935⟩,⟨⟨Z970,(R Z6440 u116 116),Z970,Z970⟩,Z2304,Z3619,Z5190⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5656 u42 42) u106 106),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1202 24),(R Z6776 u116 116),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2774 u38 38),Z4178⟩,⟨⟨Z512,Z5960,Z512,Z512⟩,⟨Z1510,Z7042,Z1510,Z1510⟩,Z3096,Z4836⟩,⟨⟨(R u79 Z752 79),Z6174,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1983,(R Z7458 u116 116),Z1983,Z1983⟩,Z3351,(R (R Z5005 u42 42) u106 106)⟩,⟨⟨(R u24 Z989 24),(R Z6508 u104 104),(R u24 Z989 24),(R u24 Z989 24)⟩,(R u102 Z2394 102),Z3691,(R (R Z5261 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R (R Z5737 u42 42) u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1323 90),Z6893,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u24 Z2872 24),Z4682⟩,⟨⟨Z585,Z6012,Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7181 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3162 127),Z4882⟩,⟨⟨(R u79 Z788 79),Z6228,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,(R Z7665 u92 92),Z2083,Z2083⟩,Z3437,Z5049⟩,⟨⟨(R Z1074 u86 86),(R Z6604 u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2478,Z3767,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5484,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1095 22),Z6668,(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u49 Z2545 49),Z3861⟩,⟨⟨Z380,Z5836,Z380,Z380⟩,⟨Z1399,Z6937,Z1399,Z1399⟩,Z2961,Z4760⟩,⟨⟨(R u79 Z660 79),Z6072,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),Z7244,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z3227 u128 128),Z4916⟩,⟨⟨Z940,Z6308,Z940,Z940⟩,Z2249,Z3578,Z5136⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5596,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R Z6719 u92 92),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,(R Z2673 u36 36),Z4002⟩,⟨⟨(R u65 Z447 65),Z5857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,Z6988,Z1481,Z1481⟩,(R u127 Z3056 127),Z4801⟩,⟨⟨Z720,Z6128,Z720,Z720⟩,⟨(R u102 (R u98 Z1955 98) 102),(R (R Z7380 u104 104) u116 116),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,(R u63 Z3270 63),(R (R Z4959 u42 42) u106 106)⟩,⟨⟨(R u24 Z976 24),(R Z6464 u92 92),(R u24 Z976 24),(R u24 Z976 24)⟩,Z2345,Z3645,Z5211⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),(R Z6827 u92 92),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R (R Z2801 u86 86) u114 114),Z4426⟩,⟨⟨(R u79 Z539 79),Z5968,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1520 22),(R Z7116 u92 92),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R (R (R Z3122 u92 92) u116 116) u128 128),Z4846⟩,⟨⟨(R u79 Z757 79),Z6192,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,(R Z7486 u116 116),Z2002,Z2002⟩,Z3357,Z5010⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z6528,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,(R u63 (R u15 Z2417 15) 63),Z3716,Z5265⟩⟩,⟨⟨⟨(R u15 Z314 15),Z5750,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1333 90),Z6900,(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R (R (R Z2906 u104 104) u116 116) u128 128),Z4734⟩,⟨⟨(R Z612 u92 92),Z6022,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7191,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3166 127),(R (R Z4886 u42 42) u106 106)⟩,⟨⟨(R u79 Z793 79),Z6244,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2122,(R (R Z7685 u92 92) u116 116),Z2122,Z2122⟩,Z3460,Z5053⟩,⟨⟨(R u24 (R u22 Z1079 22) 24),(R Z6618 u116 116),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,(R (R Z2504 u104 104) u128 128),Z3793,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5489 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z6684,Z1142,Z1142⟩,Z2594,Z3873⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5841 u42 42) u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1403,(R Z6971 u92 92),Z1403,Z1403⟩,(R (R Z2990 u26 26) u42 42),Z4766⟩,⟨⟨Z689,Z6084,Z689,Z689⟩,⟨(R u100 (R u98 Z1846 98) 100),Z7270,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,(R u127 Z3254 127),Z4920⟩,⟨⟨Z950,(R Z6322 u104 104),Z950,Z950⟩,(R u100 Z2285 100),Z3587,(R (R Z5165 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5606,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1192 24),(R Z6728 u116 116),(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u113 Z2727 113),Z4034⟩,⟨⟨Z455,Z5864,Z455,Z455⟩,⟨Z1496,(R (R Z7019 u104 104) u116 116),Z1496,Z1496⟩,Z3068,Z4810⟩,⟨⟨(R u79 Z743 79),Z6148,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1959 102),(R (R Z7427 u92 92) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3317,Z4965⟩,⟨⟨(R u24 Z981 24),(R Z6476 u92 92),(R u24 Z981 24),(R u24 Z981 24)⟩,Z2352,Z3663,Z5219⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5705,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1268 90),Z6837,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u127 Z2837 127),(R (R Z4526 u42 42) u106 106)⟩,⟨⟨(R u79 Z551 79),Z5988,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),(R Z7121 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u63 Z3126 63),Z4856⟩,⟨⟨(R u15 Z762 15),Z6204,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R Z7635 u92 92),Z2029,Z2029⟩,Z3395,(R (R Z5037 u42 42) u106 106)⟩,⟨⟨Z1023,Z6580,Z1023,Z1023⟩,(R u127 (R u79 Z2443 79) 127),Z3758,Z5289⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z5818 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z6908,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z4740⟩,⟨⟨Z618,Z6034,Z618,Z618⟩,⟨(R u24 Z1617 24),Z7197,(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z3197,Z4892⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6252,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7715 u104 104) u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3493,Z5062⟩,⟨⟨(R u22 Z1083 22),Z6628,(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u49 Z2515 49),Z3799,Z5440⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17632 ok17632)
