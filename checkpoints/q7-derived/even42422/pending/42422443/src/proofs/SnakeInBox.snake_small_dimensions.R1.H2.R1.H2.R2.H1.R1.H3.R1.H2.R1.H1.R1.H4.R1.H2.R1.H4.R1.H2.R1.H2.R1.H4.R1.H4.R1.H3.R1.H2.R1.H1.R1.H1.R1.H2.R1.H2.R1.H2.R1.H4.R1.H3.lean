import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s30719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 7674647252368028483596) (lf 57349)) (node (lf 270359) (lf 113262784528460) (lf 7674737345251296985138) (lf 270359)) (node (lf 96718788228421268288241696) (lf 837769590141796404) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520916) (lf 122609640030256) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 79174032212100) (lf 3309923) (lf 7305712375291212873748) (lf 79174032212100)) (node (lf 88858040197222780681601030) (lf 8264961079325340647440) (lf 9003074071839315427408) (lf 88858040197222780681601030)) (node (lf 1053962173196812426) (lf 1135024762163740748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980484331) (lf 936856487451033668) (lf 16980484331) (lf 16980484331))) (node (node (lf 82209907429028706310520840) (lf 100066497314840) (lf 846777889042399268) (lf 82209907429028706310520840)) (node (lf 1369121227842846736) (lf 1008911876090232856) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 50033618231379) (lf 1004403881369075724) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615707) (lf 6567671468958578475016) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 927837191689322542) (lf 8707854085975643488294) (lf 12282159239)) (node (lf 31339772813337) (lf 954858784151683112) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 12818186276) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 7674647250169005228040) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3227973) (lf 8707745985290935238668) (lf 1204363)) (node (lf 1826971) (lf 1135020368882270286) (lf 7674755362948341383224) (lf 1826971)) (node (lf 1663171) (lf 1008911876090232884) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095471648) (lf 909832140035276850) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 11476885643) (lf 3219847) (lf 7674728321559367811092) (lf 11476885643)) (node (lf 31339370061861) (lf 8043735258429244735504) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132727140365) (lf 9298167937122211463254) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941713) (lf 1004413780866187334) (lf 1941713) (lf 1941713))) (node (node (lf 936836693155217544) (lf 123156241842200) (lf 1098986069003108388) (lf 936836693155217544)) (node (lf 1089971177395601554) (lf 1135026961187029016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 990868890211549196) (lf 1744981) (lf 1744981)) (node (lf 68727329366077) (lf 6936642379230459625480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 116559171977268) (lf 882803388063301680) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 1008906378532012072) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 115461539381284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375385) (lf 7453367386077380771848) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 9002956940865608237068) (lf 4630814725)) (node (lf 6510092321) (lf 1135026965952036954) (lf 8707773033276978577468) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 1008906378532192310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 891817741928415288) (lf 1990851) (lf 1990851))) (node (node (lf 9731940491) (lf 123156241842243) (lf 9003001981259928535060) (lf 9731940491)) (node (lf 15771984011) (lf 100059182333976) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644899552838074382) (lf 828737104602660872) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16309182643) (lf 1004423676739420234) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 107212853313564) (lf 1099008059235991588) (lf 15944596496403)) (node (lf 31339638464533) (lf 864776894657495068) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 81370236190740) (lf 7852433429) (lf 7852433429)) (node (lf 1139548161054572732) (lf 891787497707962376) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537319477269) (lf 981884785264377910) (lf 936856480001851440) (lf 33537319477269)) (node (lf 68723839311931) (lf 963886874261880872) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817037) (lf 990883183862710310) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195173) (lf 8117513223126915891208) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 765693303735009300) (lf 10134560903)) (node (lf 10773132748219717271556) (lf 79169937801232) (lf 9002947964452679057476) (lf 10773132748219717271556)) (node (lf 663561) (lf 8265069192104676802624) (lf 663561) (lf 663561)) (node (lf 16040960235) (lf 936853738470637628) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 101158828245028) (lf 13892722831)) (node (lf 61026049810471) (lf 105557411659800) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465229) (lf 1004423672310235144) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 1098993770618060882) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 105564055535656) (lf 7231952430489609371686) (lf 954848892909928580)) (node (lf 93696104730989123407855654) (lf 981870486714155036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 936853735786283028) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023615) (lf 9002758780282980319240) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730843) (lf 1135009371618508858) (lf 1098992666072973360) (lf 121508719730843)) (node (lf 16980123837) (lf 819750794793762862) (lf 16980123837) (lf 16980123837)) (node (lf 51132995575837) (lf 1062954526829281322) (lf 51132995575837) (lf 51132995575837)) (node (lf 3457327) (lf 891789696731217932) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 7453313345080875483148) (lf 155655)) (node (lf 778267) (lf 117660831105100) (lf 9002956961756329164850) (lf 778267)) (node (lf 869299194305118368) (lf 1135007169977434164) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135028616763703452) (lf 134153237332016) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1138699) (lf 3260781) (lf 7231952420594004721684) (lf 1138699)) (node (lf 100617059360903) (lf 7822284257551779889168) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162635) (lf 7896161339924160348238) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960527) (lf 945863680263340100) (lf 7449960527) (lf 7449960527))) (node (node (lf 79724190736521) (lf 107215269134360) (lf 1062950674377408548) (lf 79724190736521)) (node (lf 32439284441139) (lf 119852807847960) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 1004410478438940684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599019) (lf 7305541231908302716936) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 990885382684278826) (lf 13745439023113)) (node (lf 35737953542185) (lf 105557411659816) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839167513) (lf 122607894986788) (lf 5839167513) (lf 5839167513)) (node (lf 3244301) (lf 7305739390291907379208) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3162439) (lf 8117459182130410602508) (lf 1597587)) (node (lf 1564815) (lf 981901280086278228) (lf 9002947957855609290808) (lf 1564815)) (node (lf 97926681115943859833552900) (lf 123151745384500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714698912) (lf 1004418177570586674) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 15944059559947) (lf 3506557) (lf 7453376399873705295892) (lf 15944059559947)) (node (lf 10920724719606218145800) (lf 8265105194513416765456) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928551661581) (lf 134153237332063) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 1004418178912763974) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 89620666974236) (lf 1098987168514752548) (lf 5570207763)) (node (lf 31339638579237) (lf 85767007567900) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933397) (lf 1062972117002059788) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792889672658288700) (lf 7674512142180183867400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 119857706909748) (lf 882806686598234160) (lf 10537361555)) (node (lf 138001394393267) (lf 1008908577555300392) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 122610311200804) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 8707745983091911983112) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 81367081975828) (lf 10000375941)) (node (lf 12953329809) (lf 79167521751056) (lf 9003002003250161090620) (lf 12953329809)) (node (lf 113263053914246) (lf 8265006138411358617658) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315693637) (lf 936853738202202168) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 828753594659684388) (lf 10537279629)) (node (lf 15906201741) (lf 113254932480024) (lf 15906201741) (lf 15906201741)) (node (lf 131405666967751) (lf 882810539452432392) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329300533) (lf 1098989372571549770) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 828753594659766310) (lf 46731190542357)) (node (lf 64325524299813) (lf 1134992876326256668) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 860288693830090772) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056879) (lf 990866690986508296) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 864793393975787578) (lf 1098986069003108400) (lf 51131384569877)) (node (lf 35738221977629) (lf 981902372551442472) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605909) (lf 105014769352746) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326245) (lf 666609713080860684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 801722100888240148) (lf 13355835527)) (node (lf 10773348927598900822020) (lf 1134986279256391696) (lf 9003002007648207601732) (lf 10773348927598900822020)) (node (lf 50032947060747) (lf 8265105220901695832128) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943819) (lf 990896933999181884) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 963859940119330832) (lf 111055640854564) (lf 13892706439)) (node (lf 96218744414351) (lf 123151745187864) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 2023639) (lf 1062970465587028060) (lf 2023639) (lf 2023639))) (node (node (lf 116558702747780) (lf 116559171977256) (lf 7305757421183091310630) (lf 116558702747780)) (node (lf 135802102669491) (lf 8265069172313467502620) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 1004418175557320724) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8658067553) (lf 828737101985349640) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 927847087293972544) (lf 1098999263142838320) (lf 121506840682637)) (node (lf 1564735) (lf 864786791067549742) (lf 1564735) (lf 1564735)) (node (lf 105180088500219139439820828) (lf 105015708942384) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244337) (lf 1062926485121433612) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7453331359479384997900) (lf 1138821)) (node (lf 1319067) (lf 138549404860492) (lf 7674692312553558081592) (lf 1319067)) (node (lf 106115624272032) (lf 963872580610506804) (lf 106115624272032) (lf 106115624272032)) (node (lf 778331) (lf 860290894866645042) (lf 778331) (lf 778331))) (node (node (lf 2885902347) (lf 3482023) (lf 7305757411287486660628) (lf 2885902347)) (node (lf 100066766635142) (lf 963849490866470928) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 8043744299713359953998) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 1004423676336767044) (lf 1958095) (lf 1958095))) (node (node (lf 114908697043081) (lf 113262784528408) (lf 990895278289027108) (lf 114908697043081)) (node (lf 32439284424723) (lf 963883575726948376) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605361361107) (lf 909804096918732812) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315707) (lf 8707493781512778776584) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893641) (lf 102265520603188) (lf 7305739408983605051434) (lf 1677893641)) (node (lf 11511025036863824265240) (lf 117653515960360) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 794709) (lf 107758515421220) (lf 794709) (lf 794709)) (node (lf 3408145) (lf 9002839845076273135624) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 8117477196528920117260) (lf 1409359877)) (node (lf 2214830097) (lf 981902379597906006) (lf 7748515319844572790844) (lf 2214830097)) (node (lf 116561454579844) (lf 1008922871206674484) (lf 116561454579844) (lf 116561454579844)) (node (lf 942181) (lf 1062954527366152242) (lf 942181) (lf 942181))) (node (node (lf 42332338626565) (lf 3473791) (lf 8117477200926966628372) (lf 42332338626565)) (node (lf 10994520702000933650442) (lf 85764591550488) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114947084) (lf 666607518017028104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 1062972120894373958) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 107212853116956) (lf 1062960569982205988) (lf 12013707411)) (node (lf 33538661834773) (lf 1008892084880736284) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 105013292859412) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245757) (lf 9002677715489687502856) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 138551552344116) (lf 891816085010481200) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 1135012667535654952) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 134148203995172) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522845) (lf 8707754990291166740488) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3293523) (lf 882786895388770324) (lf 1105927)) (node (lf 303139) (lf 79169937670160) (lf 9002902928456405270596) (lf 303139)) (node (lf 581701) (lf 9298113878533520130106) (lf 581701) (lf 581701)) (node (lf 6778560549) (lf 882810542942093372) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 107212047810576) (lf 990883183660941348) (lf 3154255887)) (node (lf 15839084684) (lf 123151745089560) (lf 15839084684) (lf 15839084684)) (node (lf 131405532717199) (lf 1004411577682149384) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724904574675183108148) (lf 990906273606893648) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980732527781374738436) (lf 1008895937198424092) (lf 936839987327270950) (lf 83418980732527781374738436)) (node (lf 93091568025198314593222676) (lf 8264979100320919928860) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 882810540257738772) (lf 134704470319301) (lf 134704470319301)) (node (lf 974959) (lf 6567788562548890320904) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 1098987168514752560) (lf 85837127663781805736280076)) (node (lf 11658900734477227950108) (lf 1135026961187029032) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725718605853) (lf 882798991828877354) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424553) (lf 7305577262904345001996) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3408225) (lf 909808493555744788) (lf 1122313)) (node (lf 56628003282983) (lf 7822203192758487072784) (lf 9003074066341757288518) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 981897974504865868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 1098981670956818492) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 134148203610148) (lf 26939175854093)) (node (lf 1071961176664227982) (lf 963870381587218456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 666609717040283660) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577650871) (lf 1099000919389798492) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 123156241842216) (lf 7453367402570055188518) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 8265105201110486532124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839052823) (lf 1062954525352886292) (lf 5839052823) (lf 5839052823)) (node (lf 3187075) (lf 909801896485978120) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 963877535526600768) (lf 7305739413381651562546) (lf 121508719730829)) (node (lf 516143) (lf 954858784151928878) (lf 516143) (lf 516143)) (node (lf 123709890977949) (lf 107764957872176) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195187) (lf 882782497342357516) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 7305793435686459179020) (lf 1138823)) (node (lf 1826977) (lf 963883583041880142) (lf 7674728341350577111096) (lf 1826977)) (node (lf 614467) (lf 927847081589604404) (lf 614467) (lf 614467)) (node (lf 1827035) (lf 1004410480989077554) (lf 1827035) (lf 1827035))) (node (node (lf 11476770955) (lf 3342709) (lf 8117414150532183326740) (lf 11476770955)) (node (lf 22542605918217) (lf 7896134284241535614992) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 8265123246295321624660) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674566190327676371080) (lf 116561319460888) (lf 936856480001851428) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 1008922871206674456) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 1004417075508805644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298289549712696230074) (lf 6272559592575707807752) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 10939367476) (lf 7674728333653995716650) (lf 1269787)) (node (lf 1531963) (lf 864791188308672552) (lf 1531963) (lf 1531963)) (node (lf 1549291054145634328) (lf 122608834625572) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3178773) (lf 8117414143935113560072) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 8117504218126684389388) (lf 2483134469)) (node (lf 4362346521) (lf 1135024766928781398) (lf 7674737350748855124028) (lf 4362346521)) (node (lf 5302181895) (lf 864791189114060854) (lf 5302181895) (lf 5302181895)) (node (lf 106994141370981130044981282) (lf 1004406083345154104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797112474236461066) (lf 102265520676922) (lf 8707800032884510294036) (lf 9887797112474236461066)) (node (lf 12550791339) (lf 1008892084880637976) (lf 12550791339) (lf 12550791339)) (node (lf 61028197556295) (lf 122604673597448) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 1004417079669555274) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 1062963868517138468) (lf 12013756563)) (node (lf 64324987412501) (lf 7822203199355556839452) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852499029) (lf 1004393986301149204) (lf 7852499029) (lf 7852499029)) (node (lf 139104664395965) (lf 801715503818375176) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944730714125) (lf 100066497495094) (lf 1062952873400696880) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 123151745384488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 860285396503117862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473695) (lf 9002920909869565952008) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 747678905225494548) (lf 2617434119)) (node (lf 1368227) (lf 783705503087001616) (lf 8707773037675025088580) (lf 1368227)) (node (lf 581641) (lf 963875879145537600) (lf 581641) (lf 581641)) (node (lf 1925227) (lf 1004411581171810364) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 891806189405683748) (lf 5301985295)) (node (lf 1433647) (lf 954858784151683096) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 1004417075240370184) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662549) (lf 1098992666073096272) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840616371656237060) (lf 95668450738216) (lf 7231925408891845099558) (lf 83418980840616371656237060)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 891794096455729172) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056415) (lf 7305658325498614562824) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186389) (lf 981886984287633466) (lf 1098989367538040880) (lf 103914386186389)) (node (lf 12685107357) (lf 864786790262145070) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057741) (lf 936842187357421610) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260715) (lf 9002677717688710758412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2751668233) (lf 3539297) (lf 1098959680723877908) (lf 2751668233)) (node (lf 30239724199943) (lf 927820693310439440) (lf 8707854105766852788298) (lf 30239724199943)) (node (lf 129206509461643) (lf 1008922871206674508) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639370194860933196) (lf 1004411581708681284) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 44533509398541) (lf 10939072536) (lf 891810587452260388) (lf 44533509398541)) (node (lf 35737416622097) (lf 954865381221548056) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027448465) (lf 105012756086796) (lf 14027448465) (lf 14027448465)) (node (lf 16510779576) (lf 5460866824533992112136) (lf 16510779576) (lf 16510779576))) (node (node (lf 5838659591) (lf 837765199141748782) (lf 8117477210822571278374) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 95661001654312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 105014500835364) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 1098953083654111240) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 1008913531800387648) (lf 9002857882564526833714) (lf 8117414157133615939724)) (node (lf 1564847) (lf 8265096203806836424750) (lf 1564847) (lf 1564847)) (node (lf 139103322218709) (lf 122609103093808) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326259) (lf 990868890009862156) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 9002812825677532119052) (lf 90117)) (node (lf 270351) (lf 116559171977292) (lf 9002902918560800620594) (lf 270351)) (node (lf 96718788228421268288176160) (lf 864791188308672564) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1008927827197329564) (lf 120952655151152) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 9195012228) (lf 3342691) (lf 7674647256766074994708) (lf 9195012228)) (node (lf 88859811120685952419553314) (lf 837748700628860944) (lf 9003002015344788996178) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 1008926169741606988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941739) (lf 936856481008582724) (lf 1941739) (lf 1941739))) (node (node (lf 82209907429036952849072140) (lf 107214597963800) (lf 882806686598234148) (lf 82209907429036952849072140)) (node (lf 1369129474381430800) (lf 113254932774936) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102158438020456222141603906) (lf 860290892316508172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 6789032397843495747592) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 954858789453594670) (lf 846770192460939306) (lf 14429642887)) (node (lf 35737953558569) (lf 1008901980485435432) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 105015306240036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 9002812823478508863496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3260741) (lf 9002893890470824935436) (lf 1335435)) (node (lf 1237135) (lf 963886879429279828) (lf 8707773031077955321912) (lf 1237135)) (node (lf 1728707) (lf 1135012667535654964) (lf 1728707) (lf 1728707)) (node (lf 123709890896033) (lf 936853737799548978) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624369291) (lf 3375485) (lf 7748515297854340235284) (lf 13624369291)) (node (lf 26940786647049) (lf 8265096187314162008080) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 9298167939321234718810) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973843152) (lf 936857586962661446) (lf 15973843152) (lf 15973843152))) (node (node (lf 1204243) (lf 123158389325848) (lf 909835981346619428) (lf 1204243)) (node (lf 1089973376418857106) (lf 1135030259721961496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820755) (lf 1004423672578670604) (lf 6241820755) (lf 6241820755)) (node (lf 68727329235005) (lf 7231790284410349322248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644179) (lf 116561319460916) (lf 936846584397054000) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 864793387331960872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357895706) (lf 122609640030244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424537) (lf 7674728314962298044424) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 8707854071681992327180) (lf 9463472261)) (node (lf 10805813393) (lf 1135030262339436640) (lf 8117504244514963456060) (lf 10805813393)) (node (lf 118211393151111) (lf 8265105215404137693238) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 1004411580903374904) (lf 1990819) (lf 1990819))) (node (node (lf 10537246859) (lf 89619861536784) (lf 9003074038853966594068) (lf 10537246859)) (node (lf 8633913991695749628042) (lf 102258474024984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 1004403881100640264) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 1062960575552520266) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29138736029715) (lf 927831143905607708) (lf 765703199339659302) (lf 29138736029715)) (node (lf 64325255864357) (lf 85767007666204) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 860285395295158292) (lf 64327672045637) (lf 64327672045637)) (node (lf 1139548160517701820) (lf 909801896485879816) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51129505521685) (lf 1008906383028650038) (lf 945863679390810160) (lf 51129505521685)) (node (lf 33539064504349) (lf 981901273039798312) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057755) (lf 1004423674323501094) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227941) (lf 9002956938666584981512) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 7305676346494193844244) (lf 11208302727)) (node (lf 10773348927599102173218) (lf 927820693310341136) (lf 8117513256112264724548) (lf 10773348927599102173218)) (node (lf 1663051) (lf 7896161332227578953792) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 936852082962071612) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745222795) (lf 927848735286345744) (lf 103358119936036) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 5100699672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 1062954524547579912) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986896951) (lf 1098993765584724050) (lf 7986896951) (lf 7986896951))) (node (node (lf 116558702747794) (lf 107215269134376) (lf 7305739406784581795878) (lf 116558702747794)) (node (lf 93696104730989123407757334) (lf 1008892084881031196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 936830092729516052) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1958111) (lf 765686706665242632) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 1135014320964337722) (lf 990907372917112880) (lf 88521223348365)) (node (lf 139101174472861) (lf 7822239238048180518958) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718556701) (lf 1098983323848310826) (lf 68725718556701) (lf 68725718556701)) (node (lf 3506479) (lf 909804095509135372) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 7674674273965792755724) (lf 155659)) (node (lf 188431) (lf 119857706909772) (lf 9003074055346641010738) (lf 188431)) (node (lf 106115624304824) (lf 864793387331960884) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135030266232471708) (lf 134148203995184) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 2885787659) (lf 3309933) (lf 7674674278363839266836) (lf 2885787659)) (node (lf 819750800901554310) (lf 8265006115321614434320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 8043735292514105196622) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727))) (node (node (lf 114908697059469) (lf 10939367448) (lf 1098979471933243428) (lf 114908697059469)) (node (lf 30240126951443) (lf 123151745384472) (lf 30240126951443) (lf 30240126951443)) (node (lf 120410953392339) (lf 891789698409218060) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599003) (lf 7453115184498247565320) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301653) (lf 1135002774548742190) (lf 1062942977795948586) (lf 31337759301653)) (node (lf 35737953542169) (lf 5100699688) (lf 35737953542169) (lf 35737953542169)) (node (lf 794711) (lf 105015977410596) (lf 794711) (lf 794711)) (node (lf 3293453) (lf 7453313342881852227592) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 9002902897670079692812) (lf 7158066364012550996100)) (node (lf 1826959) (lf 1008922875703066708) (lf 7305793462074738245692) (lf 1826959)) (node (lf 14228693186) (lf 138546787221556) (lf 14228693186) (lf 14228693186)) (node (lf 123709957996704) (lf 990896933328093234) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 42332338626571) (lf 3539325) (lf 9002902902068126203924) (lf 42332338626571)) (node (lf 1400875) (lf 8265123208911926280208) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 860264503768612872) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 990900776048754758) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 107212853018652) (lf 936859778536783908) (lf 5570453523)) (node (lf 31339638579221) (lf 954848888546983964) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 1098983321835044876) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 7748299118475156291592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 123156241842228) (lf 891813885987192880) (lf 10537361547)) (node (lf 138001394393259) (lf 105558217064488) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 129755190755364) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440925) (lf 9002893888271801679880) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 801722100888141844) (lf 13221601413)) (node (lf 15100813457) (lf 783705503086870544) (lf 7453376426261984362564) (lf 15100813457)) (node (lf 117661100425350) (lf 9298023806540972556346) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315693605) (lf 1062954527768805432) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537246853) (lf 89619861667856) (lf 846767993437601828) (lf 10537246853)) (node (lf 15906349197) (lf 116553870016536) (lf 15906349197) (lf 15906349197)) (node (lf 114912858267791) (lf 882780300131205128) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329169461) (lf 1098989367538212938) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 846767993437683750) (lf 46732801155093)) (node (lf 64325524299797) (lf 7084369465202851627036) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 1004403881905946644) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056863) (lf 1062924286098178056) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 878307492936286266) (lf 936857579513495600) (lf 51131384569869)) (node (lf 68723839311925) (lf 1008923970718318632) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398294557) (lf 860285396771553322) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162407) (lf 666609713886167052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 828743699055116308) (lf 11208417415)) (node (lf 1368103) (lf 783705503489703952) (lf 9003074065242245660740) (lf 1368103)) (node (lf 50033081278475) (lf 9298167925027583557696) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 990895278490615868) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892968591) (lf 963877532305375248) (lf 114354578391076) (lf 13892968591)) (node (lf 855780147877691534) (lf 864791188308672536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 1098953083654496264) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023607) (lf 1062972122370768988) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 116561319460904) (lf 7453331373773036159014) (lf 1237015)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 990896931314827284) (lf 1761367) (lf 1761367)) (node (lf 8658067521) (lf 846751500763267080) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 927848738507571264) (lf 1099008059235991600) (lf 103914386137229)) (node (lf 532543) (lf 7822284274044454305838) (lf 532543) (lf 532543)) (node (lf 105181121531399715726983196) (lf 122607894986800) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3260721) (lf 1098955282677268492) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7674692288364302270476) (lf 1204357)) (node (lf 1319063) (lf 138551552344140) (lf 9002857885863061717048) (lf 1319063)) (node (lf 1597507) (lf 1008908577555300404) (lf 1597507) (lf 1597507)) (node (lf 778327) (lf 1004406082942500914) (lf 778327) (lf 778327))) (node (node (lf 5033517067) (lf 3178869) (lf 7453331363877431509012) (lf 5033517067)) (node (lf 819750800901554310) (lf 981863889644388368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625469003) (lf 8265105228598277226574) (lf 59929625469003) (lf 59929625469003)) (node (lf 1958063) (lf 1062957277017636932) (lf 1958063) (lf 1958063))) (node (node (lf 114909770817677) (lf 116553869975576) (lf 1098981670956531748) (lf 114909770817677)) (node (lf 63225878470707) (lf 981897974504865816) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410819158163) (lf 1004413776973873164) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846250203) (lf 9002641686692668473352) (lf 16846250203) (lf 16846250203))) (node (node (lf 3825410069) (lf 107214866432052) (lf 7453313361573549899818) (lf 3825410069)) (node (lf 11511056563710483300376) (lf 119852807651368) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510256153) (lf 122608700391460) (lf 6510256153) (lf 6510256153)) (node (lf 3440913) (lf 7231970428395444469768) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 8707773006888699510796) (lf 2483101701)) (node (lf 4362346525) (lf 1008923975214694486) (lf 8117450201319434911804) (lf 4362346525)) (node (lf 1630279) (lf 1135023662652096564) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1098983324385181746) (lf 876647) (lf 876647))) (node (node (lf 42333143965709) (lf 3506559) (lf 9002920916466635718676) (lf 42333143965709)) (node (lf 10994736881380318601250) (lf 864776894657298456) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100344827939109294114897932) (lf 1004384089891045384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846332147) (lf 1098987168514957382) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 1098989367538040868) (lf 14161191059)) (node (lf 64325524299827) (lf 1134992876326158364) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 81370236092436) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067049149) (lf 747672307484622856) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 837769597188259894) (lf 909830483788398640) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 116553870311464) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 134155384815652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359007) (lf 9002902895471056437256) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 891794094777729044) (lf 1543577607)) (node (lf 319523) (lf 954842291477086224) (lf 7674755369545411149892) (lf 319523)) (node (lf 4765294601) (lf 9298167921729048674362) (lf 4765294601) (lf 4765294601)) (node (lf 7449927751) (lf 882808887433527356) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301739535) (lf 819744752043212816) (lf 1062940778772611108) (lf 5301739535)) (node (lf 129754989936780) (lf 138546786926616) (lf 129754989936780) (lf 129754989936780)) (node (lf 131405532684431) (lf 909832137216704520) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676543674628493180980) (lf 1004423677142073424) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371656237074) (lf 1008913529384468508) (lf 990883183661023270) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 882786897200971796) (lf 117112149942421) (lf 117112149942421)) (node (lf 115457138689183988937637950) (lf 6789149491433807593480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 927848738104918074) (lf 936859778536783920) (lf 85837127663780156267462668)) (node (lf 12953559227) (lf 1135030259721961512) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767885) (lf 891806191083634730) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162411) (lf 7674512144379207122956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 936830091722620948) (lf 22541666230281)) (node (lf 30239321546759) (lf 8264925050528321617936) (lf 8117504252211544850506) (lf 30239321546759)) (node (lf 99740291233316286277107722) (lf 1008919572671742028) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 1099000917242314812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 1134996725959720976) (lf 828760191729549348) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 1008906378532012056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 105012755988492) (lf 6510223377) (lf 6510223377)) (node (lf 2023669) (lf 1099008064269221996) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 138549404860456) (lf 7674728331454972461094) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 8265123215508996046876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1062930883168428052) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 936823494652854280) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 981890282822516800) (lf 7674674294856513683506) (lf 6936696433977169445004)) (node (lf 1581247) (lf 1008901980485681198) (lf 1581247) (lf 1581247)) (node (lf 139103053766869) (lf 107758515421232) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227955) (lf 891789696731316236) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 7453367388276404027404) (lf 1204359)) (node (lf 1269911) (lf 1008919577168183374) (lf 7748515317645549535288) (lf 1269911)) (node (lf 680003) (lf 954868679756480564) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 891817741525762098) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 3252619) (lf 8707709960891962720276) (lf 13624254603)) (node (lf 31339370061863) (lf 8043708236831480463376) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 9298140914424935563348) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958125) (lf 1098986069003329604) (lf 1958125) (lf 1958125))) (node (node (lf 936828446616682632) (lf 117658683621400) (lf 945863679390810148) (lf 936828446616682632)) (node (lf 133602945163411) (lf 1135023662652096536) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929188018558074372242) (lf 945860934504169484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 666607514862911496) (lf 2072701) (lf 2072701))) (node (node (lf 1946378259) (lf 13086851124) (lf 9002902914162754109482) (lf 1946378259)) (node (lf 33539064487979) (lf 100060658843688) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 111063492804644) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 8707709954294892953608) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 8707800028486463782924) (lf 4630618117)) (node (lf 6509830169) (lf 1008926174237950042) (lf 8117459208518689669180) (lf 6509830169)) (node (lf 6912925767) (lf 7822284278442500816950) (lf 6912925767) (lf 6912925767)) (node (lf 1990891) (lf 882810542673657912) (lf 1990891) (lf 1990891))) (node (node (lf 9887797112474035109892) (lf 107215269134371) (lf 9002947938064399990804) (lf 9887797112474035109892)) (node (lf 11745452171) (lf 1134992876326060056) (lf 11745452171) (lf 11745452171)) (node (lf 100948774286038799349235726) (lf 105012487651336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 945866978798223434) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 1098992666072973348) (lf 14161240211)) (node (lf 33538930286629) (lf 8264925057125391384604) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820693) (lf 860280997248581652) (lf 6241820693) (lf 6241820693)) (node (lf 139104127525053) (lf 828737101985251336) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025429) (lf 927848737836482614) (lf 1098981670956531760) (lf 33537051025429)) (node (lf 1548349) (lf 138546787221544) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 860288695038050342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490079) (lf 8117504215927661133832) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 6567788569145960087572) (lf 4765048839)) (node (lf 1400995) (lf 79168327188496) (lf 9002920942854914785348) (lf 1400995)) (node (lf 663621) (lf 981890277923455040) (lf 663621) (lf 663621)) (node (lf 7315742795) (lf 909832140706365500) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 909820588183601188) (lf 9731956875)) (node (lf 26941189349415) (lf 1008901980485435416) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 945860934235734024) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576213) (lf 990907373118521426) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670547) (lf 10939170856) (lf 7453286337776762372134) (lf 117108525670547)) (node (lf 65424633258007) (lf 927827290380402716) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206549) (lf 1004411578487455764) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056383) (lf 7674593206973476683784) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230805) (lf 981891933633462330) (lf 945870276460675120) (lf 121506572230805)) (node (lf 16980091067) (lf 95662612316206) (lf 16980091067) (lf 16980091067)) (node (lf 53332555702301) (lf 990896932791222314) (lf 53332555702301) (lf 53332555702301)) (node (lf 3309867) (lf 76969035464716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 6789203541226405904404) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 963849490866274320) (lf 9003074068540780544074) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 1135023662652096588) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639378441399517260) (lf 909834889686761540) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 44533509398537) (lf 95668450738200) (lf 936846584397053988) (lf 44533509398537)) (node (lf 35737416572945) (lf 105558217064472) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206673) (lf 860285394758287372) (lf 15101206673) (lf 15101206673)) (node (lf 2056315) (lf 630578717038575624) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 8707773021182350671910) (lf 5838921751)) (node (lf 1515577) (lf 819750793317302312) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 122606686879780) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 6789203534629336137736) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 1135012670153392192) (lf 7305793456577180106802) (lf 8117414155484147122316)) (node (lf 1581121) (lf 9298113871936450363438) (lf 1581121) (lf 1581121)) (node (lf 123709890928797) (lf 114362027737136) (lf 123709890928797) (lf 123709890928797)) (node (lf 3424565) (lf 1062926485121531916) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 7231952416195958210572) (lf 155653)) (node (lf 778273) (lf 116561319460940) (lf 9002920932959310135346) (lf 778273)) (node (lf 96718788228421268019740704) (lf 954863182198259764) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9298167940976811344028) (lf 122610311200816) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9664798854) (lf 3178861) (lf 7748434233061047418900) (lf 9664798854)) (node (lf 88859811084653856798556166) (lf 864770298393133072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1135026961187029068) (lf 44535388921925) (lf 44535388921925)) (node (lf 2072813) (lf 1004417079266902084) (lf 2072813) (lf 2072813))) (node (node (lf 82209907429036952849072136) (lf 107214866432024) (lf 891813885987192868) (lf 82209907429036952849072136)) (node (lf 1369129474381381648) (lf 116553870311448) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 102157552558725185994768402) (lf 882810539720867852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255135803) (lf 6936606350433440595976) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 909820588183650346) (lf 14429905047)) (node (lf 35737953558553) (lf 100059182432296) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272597) (lf 122607492284452) (lf 6510272597) (lf 6510272597)) (node (lf 3178765) (lf 6936804508817045258248) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3293509) (lf 7453376395475658784780) (lf 1597579)) (node (lf 1564823) (lf 963886881576763476) (lf 7748569360841078079544) (lf 1564823)) (node (lf 1613893) (lf 116553870311476) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 936846585403932722) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624500363) (lf 3391869) (lf 8117450179329202356244) (lf 13624500363)) (node (lf 31338833158153) (lf 9298113855443775946768) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468997) (lf 105015977697340) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 936857580520210502) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 138549404860440) (lf 936857579513495588) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 85765396955164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933445) (lf 1062954524816015372) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792889672658419804) (lf 7305577260705321746440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107127827) (lf 117658683621428) (lf 990889780730806320) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 102259682132008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 120959097602084) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 7748515291257270468616) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 9003074034455920082956) (lf 10000343173)) (node (lf 12953329821) (lf 1135030264486920288) (lf 9002947960054632546364) (lf 12953329821)) (node (lf 117661570228418) (lf 864793388137316410) (lf 117661570228418) (lf 117661570228418)) (node (lf 133056612024482) (lf 909832140437930040) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 86321394720901) (lf 107212047581200) (lf 91262686642212) (lf 86321394720901)) (node (lf 12684976269) (lf 105557411561496) (lf 12684976269) (lf 12684976269)) (node (lf 131405666967755) (lf 860290892048072712) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 1062960569982378058) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465171) (lf 927848736091652124) (lf 8707628905994274553894) (lf 29139004465171)) (node (lf 64325255864341) (lf 954848888547082268) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 801722103908155412) (lf 51132995510293) (lf 51132995510293)) (node (lf 1139544861982818492) (lf 936823494652755976) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 33537050976269) (lf 1135007172595253302) (lf 990899676335603760) (lf 33537050976269)) (node (lf 68723570860085) (lf 1008922871206674472) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555816989) (lf 1098983323579875366) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260709) (lf 9003001974662858768392) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 7748398204264028389396) (lf 13355786375)) (node (lf 10773348921001831055364) (lf 954842291477217296) (lf 9002956971651933814852) (lf 10773348921001831055364)) (node (lf 50033081294923) (lf 8265096213702441074752) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 945860937725395004) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706443) (lf 954852740864573456) (lf 107756703318052) (lf 13892706443)) (node (lf 91277957943850287122137102) (lf 116553870114840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523155985) (lf 1062924286098661384) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558232961156) (lf 10939367464) (lf 7674674288259443916838) (lf 116558232961156)) (node (lf 101717107957927) (lf 1134992876326453276) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 945860935041040404) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1958079) (lf 9002776794681489833992) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 105564055633984) (lf 1098993765584617520) (lf 121506840682645)) (node (lf 16980091037) (lf 837765193303277614) (lf 16980091037) (lf 16980091037)) (node (lf 68725718491165) (lf 1099000916034355242) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178801) (lf 936825693676011532) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8707691942095406694412) (lf 77978150488493595035746308)) (node (lf 778255) (lf 123156241842252) (lf 7231970454783723536440) (lf 778255)) (node (lf 869299194305118368) (lf 102259682132020) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1826911) (lf 860288695843356722) (lf 1826911) (lf 1826911))) (node (node (lf 5033271307) (lf 3342701) (lf 7748461254658811691028) (lf 5033271307)) (node (lf 100067236438178) (lf 927820693310636048) (lf 100067236438178) (lf 100067236438178)) (node (lf 51132458688581) (lf 8265096221399022469198) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 990899682979577924) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697059465) (lf 13086851096) (lf 909830483788398628) (lf 114908697059465)) (node (lf 63225610018867) (lf 138546787221528) (lf 63225610018867) (lf 63225610018867)) (node (lf 133605092925651) (lf 1004411577950584844) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980598971) (lf 7674476113383164837896) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910037) (lf 100066497314868) (lf 1098971775351783466) (lf 1677910037)) (node (lf 31339638497305) (lf 113254932578344) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510272537) (lf 122608163455012) (lf 6510272537) (lf 6510272537)) (node (lf 3326221) (lf 7674674271766769500168) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3162443) (lf 7674755338759085572108) (lf 1089541)) (node (lf 8191210140627507527822) (lf 1008922877850550356) (lf 7453367414664683094076) (lf 8191210140627507527822)) (node (lf 13222035588) (lf 1008919572671742004) (lf 13222035588) (lf 13222035588)) (node (lf 843877) (lf 990889780932476978) (lf 843877) (lf 843877))) (node (node (lf 42333143932939) (lf 3359103) (lf 7674755343157132083220) (lf 42333143932939)) (node (lf 32438747488267) (lf 9298140877041540218896) (lf 32438747488267) (lf 32438747488267)) (node (lf 100344827939109294114947140) (lf 630578720997998600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255332435) (lf 1004423676470984774) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 945866977925742628) (lf 10134659219)) (node (lf 64325255864371) (lf 963856087935942684) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 1098955282677751820) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792886373586534460) (lf 8117233999950018412552) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 123158389325876) (lf 936849882931986480) (lf 12550643867)) (node (lf 138001260109995) (lf 954868679756480552) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 129749620613156) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473693) (lf 7453376393276635529224) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 828743699055018004) (lf 13221666949)) (node (lf 15101075617) (lf 79168327057424) (lf 7674737355146901635140) (lf 15101075617)) (node (lf 963883583311200390) (lf 954865381221695546) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564549) (lf 1062972119954849848) (lf 7852564549) (lf 7852564549))) (node (node (lf 702640716170477700) (lf 783715955024183312) (lf 882796790993436708) (lf 702640716170477700)) (node (lf 12617859212) (lf 117653515862040) (lf 12617859212) (lf 12617859212)) (node (lf 131405532717255) (lf 1004410478170505224) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798484) (lf 1099000918181838922) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 29139004465157) (lf 981874339434151964) (lf 882796790993518630) (lf 29139004465157)) (node (lf 64324987297813) (lf 819740899189112860) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206611) (lf 860290892853379092) (lf 134705007206611) (lf 134705007206611)) (node (lf 1007727) (lf 1098953083654012936) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 102265520750650) (lf 990900775847247920) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 1135024762163740712) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605901) (lf 860290894329774122) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211559) (lf 6567707499954620760076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 846758097833033748) (lf 13355901063)) (node (lf 30239724216359) (lf 783705505100316688) (lf 9002920943954426413126) (lf 30239724216359)) (node (lf 99740291233317385855918146) (lf 954876376337989708) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 1062954528037240892) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842263877932630150) (lf 981874338628845584) (lf 120952453464100) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 100060658843672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223437) (lf 1099000913752653832) (lf 6510223437) (lf 6510223437)) (node (lf 16577880279) (lf 1098999268176199772) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 117660831105064) (lf 7674692302657953431590) (lf 1677910035)) (node (lf 135802102669479) (lf 8265096193911231774748) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 990873288258060308) (lf 5839151175) (lf 5839151175)) (node (lf 8657838145) (lf 882780298319101960) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572181645) (lf 954870336271843392) (lf 6936804531906789441586) (lf 121506572181645)) (node (lf 516155) (lf 8265006131814288850990) (lf 516155) (lf 516155)) (node (lf 123709890978005) (lf 105015977410608) (lf 123709890978005) (lf 123709890978005)) (node (lf 3309873) (lf 6567788564747913576460) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7748479264659274694668) (lf 1335429)) (node (lf 1319055) (lf 954876381639639118) (lf 7305793459875714990136) (lf 1319055)) (node (lf 565315) (lf 1135009369000722484) (lf 565315) (lf 565315)) (node (lf 778319) (lf 882810542271004722) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3277173) (lf 7674692292762348781588) (lf 9597722763)) (node (lf 26940786663461) (lf 1008885487811264528) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688525) (lf 8265123242996786741326) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817673) (lf 116559171977240) (lf 891820483057057828) (lf 114909770817673)) (node (lf 92487031301390908245950482) (lf 1008919572671741976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 936853735249412108) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 666607514057605128) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410057) (lf 105564055535668) (lf 7674674290458467172394) (lf 3825410057)) (node (lf 12953526455) (lf 123151745187880) (lf 12953526455) (lf 12953526455)) (node (lf 696345) (lf 108864469516324) (lf 696345) (lf 696345)) (node (lf 3457297) (lf 7305757404690416893960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 9002920912068589207564) (lf 4630585349)) (node (lf 6509830173) (lf 1008923977362178134) (lf 8707746011679214305340) (lf 6509830173)) (node (lf 5839118407) (lf 1008923970718318644) (lf 5839118407) (lf 5839118407)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183))) (node (node (lf 9887580933094851559428) (lf 95668450910254) (lf 7748569341049868779540) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 85767007469592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 105012487553032) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1099000917913403462) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 945870276460675108) (lf 12013723795)) (node (lf 29140480991253) (lf 783712100559470620) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 122605478903828) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664527069) (lf 765686706262540296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 878304194132918326) (lf 936852081955274800) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 117653516156968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 105014500917286) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408159) (lf 7674755336560062316552) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 936830091722522644) (lf 2617319431)) (node (lf 352291) (lf 702640709391581200) (lf 7748542345840383574084) (lf 352291)) (node (lf 663623) (lf 927847081589702720) (lf 663623) (lf 663623)) (node (lf 7986798663) (lf 1004410481660166204) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154239499) (lf 837759150552727568) (lf 93461709930532) (lf 3154239499)) (node (lf 129754989936780) (lf 819750793317302296) (lf 129754989936780) (lf 129754989936780)) (node (lf 8781650092566125297862) (lf 909801897895477256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936101521842143284) (lf 1062963868517261392) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 83418980840614172431630340) (lf 1134996726765027356) (lf 1062940778772693030) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 864776895462899740) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 1004410478975811604) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056439) (lf 6936723444023752441864) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 954870335869190202) (lf 990902974870536240) (lf 85837127663781805736230924)) (node (lf 106115557187741) (lf 819750793317351470) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 1004411579963850794) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195179) (lf 7748299120674179547148) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1677860873) (lf 3490145) (lf 990873288056373268) (lf 1677860873)) (node (lf 56628540153895) (lf 864770297587728400) (lf 8707800062571324244042) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 963886874261880908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 891820491177246788) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 1135014318145765392) (lf 846774590507466788) (lf 26939175837705)) (node (lf 35737416622121) (lf 864793387331960856) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206735) (lf 76972189581324) (lf 15101206735) (lf 15101206735)) (node (lf 2023609) (lf 1099008059235991647) (lf 2023609) (lf 2023609))) (node (node (lf 3691175955) (lf 95668450787374) (lf 8117450189224807006246) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 9298140883638609985564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1098983322371915796) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227907) (lf 990866690986606600) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 981891934036115520) (lf 7748461271151486107698) (lf 8117288054694580748428)) (node (lf 1564859) (lf 1135002771931103278) (lf 1564859) (lf 1564859)) (node (lf 121510733455517) (lf 111063492804656) (lf 121510733455517) (lf 121510733455517)) (node (lf 3277107) (lf 909804095509233676) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 7674728317161321299980) (lf 1335431)) (node (lf 1269903) (lf 1008919579315667022) (lf 8707746009480191049784) (lf 1269903)) (node (lf 1614019) (lf 963875879145439284) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 891810589130145842) (lf 1827023) (lf 1827023))) (node (node (lf 11476787339) (lf 3449251) (lf 9002857866071852417044) (lf 11476787339)) (node (lf 26940786663433) (lf 8265069165716397735952) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 9298167936022699835476) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960209) (lf 1099000917779185732) (lf 16040960209) (lf 16040960209))) (node (node (lf 936836693155233932) (lf 117660831105048) (lf 990899676335603748) (lf 936836693155233932)) (node (lf 837769598262853778) (lf 1008923970718318616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206032956583854226) (lf 945832893937762316) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926889558125) (lf 6567707497755597504520) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946378251) (lf 113260637044788) (lf 9002956957358282653738) (lf 1946378251)) (node (lf 32439015923739) (lf 927841584031383592) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 111057050353700) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293461) (lf 9002857859474782650376) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 9002947933666353479692) (lf 2483200005)) (node (lf 4362346513) (lf 1008926176385433690) (lf 7748542341442337062972) (lf 4362346513)) (node (lf 56630151012359) (lf 9298023804341949300790) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925315) (lf 882806688410271800) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474236461060) (lf 105564055560256) (lf 8117513229723985657876) (lf 9887797112474236461060)) (node (lf 15772016811) (lf 95660598951960) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465358) (lf 74773166424072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 990902981514461258) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 878307490923020316) (lf 1098993765584617508) (lf 14161436819)) (node (lf 33538930286613) (lf 819740897712701468) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852433477) (lf 765693306889125908) (lf 7852433477) (lf 7852433477)) (node (lf 1139548161054703836) (lf 846751500763168776) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237069845) (lf 954870335600754742) (lf 891820483057057840) (lf 51129237069845)) (node (lf 35738222026805) (lf 954876376337989672) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 882796792805621798) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 8707800026287440527368) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79187223900077411688054791) (lf 3473755) (lf 6936723450620822208532) (lf 79187223900077411688054791)) (node (lf 1466531) (lf 837748699420753936) (lf 8117504248913009967172) (lf 1466531)) (node (lf 5436383241) (lf 1008911876090331200) (lf 5436383241) (lf 5436383241)) (node (lf 7315742763) (lf 909830485197799484) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 89619861962768) (lf 945849385739436068) (lf 9731956871)) (node (lf 26941189316623) (lf 100059182432280) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 945830694914506760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549845) (lf 1004423677276291154) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670533) (lf 100066497314856) (lf 8707664934791293583398) (lf 117108525670533)) (node (lf 65424633159703) (lf 954848888547278876) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 909832138022010900) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023663) (lf 8117315064743311228936) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 990906273405468720) (lf 103914386186381)) (node (lf 139100906021021) (lf 954858784151732270) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057693) (lf 990885382885965866) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326251) (lf 801717702841630732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79174032212100) (lf 3228003) (lf 6936777493816350752788) (lf 79174032212100)) (node (lf 56628003266567) (lf 1008885487811067920) (lf 8707854109065387671632) (lf 56628003266567)) (node (lf 981897982089117834) (lf 981902372551442508) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788191944845590604) (lf 909834883244310596) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 82208726765350394861289480) (lf 10939170840) (lf 945853783786012708) (lf 82208726765350394861289480)) (node (lf 11215908654132681310224) (lf 954868679756480536) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123159329751184) (lf 1004400582834143244) (lf 123159329751184) (lf 123159329751184)) (node (lf 8389615731) (lf 6124949611188743929864) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 878307492130979886) (lf 8117504232420335550502) (lf 12282159251)) (node (lf 35737953558581) (lf 837765192095219752) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 105014769303588) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326211) (lf 7231925392399170682888) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 1135014321366990912) (lf 7674728338052042227762) (lf 8117414157133615890572)) (node (lf 35738222010417) (lf 8265105211006091182126) (lf 35738222010417) (lf 35738222010417)) (node (lf 139103322218653) (lf 115461539381296) (lf 139103322218653) (lf 139103322218653)) (node (lf 3359031) (lf 1098955282677366796) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 7305739392490930634764) (lf 90119)) (node (lf 221199) (lf 117653516156963) (lf 9002947954557074407474) (lf 221199)) (node (lf 106115557171361) (lf 963870381587218484) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135030266232520860) (lf 129755190755376) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 9664798852) (lf 3244397) (lf 9002812830075578630164) (lf 9664798852)) (node (lf 88859811120682653817520134) (lf 7600923328666862616592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140427) (lf 1135030259721961548) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 945863686705791044) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849055752) (lf 105564055535640) (lf 936849882931986468) (lf 82209907429036952849055752)) (node (lf 1466419) (lf 117653516156952) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 882782499154460684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599027) (lf 7231754255613330292744) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 981880387217866798) (lf 936842186350526506) (lf 963870385950048390)) (node (lf 31339772715033) (lf 102258474123304) (lf 31339772715033) (lf 31339772715033)) (node (lf 712789) (lf 105015708942372) (lf 712789) (lf 712789)) (node (lf 3195149) (lf 7231952413996934955016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7674737324360576057356) (lf 1335443)) (node (lf 1826967) (lf 981901277938794580) (lf 8707800052675719594040) (lf 1826967)) (node (lf 5704884293) (lf 119852807847988) (lf 5704884293) (lf 5704884293)) (node (lf 123709958095008) (lf 945860937054306354) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1155085) (lf 3416479) (lf 9002893894868871446548) (lf 1155085)) (node (lf 31339370061833) (lf 8043744265628499492880) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132458639373) (lf 107764958093380) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986913395) (lf 1004417079401119814) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 138551552344088) (lf 1062958370958917668) (lf 3422724115)) (node (lf 33538930286643) (lf 864776894657396764) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852433491) (lf 1062926485121916940) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658419772) (lf 7453151213295266594824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 117660831105076) (lf 1098976173398310960) (lf 6107389979)) (node (lf 103916399648939) (lf 954865381221548072) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 120952655151140) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375389) (lf 8117450172732132589576) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 747678904554389524) (lf 13221568645)) (node (lf 15100813469) (lf 702640708586242064) (lf 8707854098070271393852) (lf 15100813469)) (node (lf 963883583311200390) (lf 7822284280641524072506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 1004413779926663224) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940485) (lf 734172510832263184) (lf 801731996492808228) (lf 9731940485)) (node (lf 15906349227) (lf 5100601368) (lf 15906349227) (lf 15906349227)) (node (lf 114912858300559) (lf 1004406080123928584) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329415221) (lf 1062972121162809418) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004497941) (lf 954852741669879836) (lf 801731996492890150) (lf 29139004497941)) (node (lf 33538661720085) (lf 1008892084880834588) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045589) (lf 1004400583371014164) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056887) (lf 945830694041714696) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 1062957271447273520) (lf 51129237020685)) (node (lf 68723570860061) (lf 1135023662652096552) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294605) (lf 1098969576328912934) (lf 51133398294605) (lf 51133398294605)) (node (lf 3309861) (lf 9003074032256896827400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 9002776801278559600660) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 1008885487810969616) (lf 8707854102468317904964) (lf 88255274414891845003001860)) (node (lf 58829979623499) (lf 9298113881832055013440) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726059) (lf 1004418178241675324) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 954870333050617872) (lf 108856349163556) (lf 11745222791)) (node (lf 91277957943849737030778894) (lf 117653515960344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223439) (lf 1098953083654234120) (lf 6510223439) (lf 6510223439)) (node (lf 2023667) (lf 1062970471157170268) (lf 2023667) (lf 2023667))) (node (node (lf 954848892909928580) (lf 13086851112) (lf 8707691956389057855526) (lf 954848892909928580)) (node (lf 101717107957911) (lf 7896134290838605381660) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 945837291984273428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1126035162746568894) (lf 801715503818473480) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 103914654638221) (lf 107215269232704) (lf 1062970465587003440) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 7822257252446690033710) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105181121531399715726983244) (lf 105015306240048) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3211569) (lf 945832893064970252) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 7305757406889440149516) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 123158389325900) (lf 7453331383668640809016) (lf 86441664369572614215221262)) (node (lf 106115624304800) (lf 954865381221548084) (lf 106115624304800) (lf 106115624304800)) (node (lf 794719) (lf 1004403883919212594) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3285391) (lf 7231970434992514236436) (lf 2885804043)) (node (lf 95668720124038) (lf 954842291477512208) (lf 95668720124038) (lf 95668720124038)) (node (lf 59928551710789) (lf 9298113889528636407886) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958123) (lf 990899676537126980) (lf 1958123) (lf 1958123))) (node (node (lf 88520417976457) (lf 113260637044760) (lf 936852081955274788) (lf 88520417976457)) (node (lf 32439150206995) (lf 954876376337989656) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211795902611) (lf 909832137485139980) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315739) (lf 8117197971152999383048) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 107214597963828) (lf 7231952432688632627242) (lf 31337759285257)) (node (lf 35737953443865) (lf 116553870114856) (lf 35737953443865) (lf 35737953443865)) (node (lf 712729) (lf 107764957872164) (lf 712729) (lf 712729)) (node (lf 3375377) (lf 8707691939896383438856) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3195211) (lf 7748542315054057996300) (lf 872488965)) (node (lf 2214830105) (lf 1135023667417153620) (lf 7674728343549600366652) (lf 2214830105)) (node (lf 116561454579844) (lf 981901273039798324) (lf 116561454579844) (lf 116561454579844)) (node (lf 876645) (lf 1004423675128807474) (lf 876645) (lf 876645))) (node (node (lf 15944059559941) (lf 3383707) (lf 7748542319452104507412) (lf 15944059559941)) (node (lf 58827831894059) (lf 9298167898639304491024) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344237589254090412032012) (lf 860268901815189512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7718199347) (lf 1062958370959122502) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 89620667072540) (lf 990902974870536228) (lf 10403094675)) (node (lf 33538661834789) (lf 981870486713860124) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995624981) (lf 1099000914021089292) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245789) (lf 8707529810309797806088) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127515) (lf 138549404860468) (lf 882808885621522480) (lf 14698127515)) (node (lf 138001260044443) (lf 1008911876090232872) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139035) (lf 134153237332004) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490077) (lf 7674737322161552801800) (lf 3490077) (lf 3490077)))) (node (node (node (lf 882786900221427845) (lf 3277139) (lf 846758097832935444) (lf 882786900221427845)) (node (lf 1335331) (lf 819734300642705424) (lf 8707755023276515573828) (lf 1335331)) (node (lf 5436399685) (lf 1008908577555447866) (lf 5436399685) (lf 5436399685)) (node (lf 7852564517) (lf 1099000916973879352) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 89619861766160) (lf 936839987327189028) (lf 1171471)) (node (lf 15839232170) (lf 119852807553048) (lf 15839232170) (lf 15839232170)) (node (lf 113813078204559) (lf 891787499385962504) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781667380) (lf 945870277333106768) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 46732801187861) (lf 981891931620196380) (lf 909818389160394790) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 7084387479601361141788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 1004406080929234964) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007711) (lf 747672308155727880) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 107214866579514) (lf 1062958370958917680) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 1008926169741606952) (lf 68723570810909) (lf 68723570810909)) (node (lf 51133398229021) (lf 882810541734133802) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227943) (lf 6936642381429482881036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 882786895388868628) (lf 13356032135)) (node (lf 25841275035655) (lf 7600842263873569800208) (lf 8117504250012521594950) (lf 25841275035655)) (node (lf 99739700883462732043010058) (lf 963883575726948428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 1098983325056270396) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 129749620228132) (lf 1187857)) (node (lf 1071961176664260750) (lf 954863182198259736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448785) (lf 860268902083624972) (lf 5436448785) (lf 5436448785)) (node (lf 16577880247) (lf 1098999263142862940) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 119857706909736) (lf 8117414160427787976742) (lf 1677910023)) (node (lf 135801968418983) (lf 9298113862040845713436) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667591) (lf 1004423673115541524) (lf 7986667591) (lf 7986667591)) (node (lf 3162371) (lf 891787497708060680) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730837) (lf 963875884313002048) (lf 7231952437086679138354) (lf 121508719730837)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 139103322218715) (lf 103360468844592) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162419) (lf 7231871351402665394188) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 8117414146134136815628) (lf 1597573)) (node (lf 1564833) (lf 954876383787122766) (lf 7453367412465659838520) (lf 1564833)) (node (lf 581699) (lf 105558217064500) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 882803389875388466) (lf 1843423) (lf 1843423))) (node (node (lf 10403029131) (lf 3309941) (lf 7748479269057321205780) (lf 10403029131)) (node (lf 31338833174565) (lf 1134986279256686608) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 8265105231896812109908) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 1062972120760156228) (lf 16040943791) (lf 16040943791))) (node (node (lf 720655664502898824) (lf 116553870237720) (lf 909834881834975268) (lf 720655664502898824)) (node (lf 92487031319405306755432466) (lf 963886874261880856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056162730178) (lf 936825694683004940) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846119099) (lf 6124985639985762959368) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 107215269134388) (lf 8117414162626811232298) (lf 84626873552489231146975240)) (node (lf 12886417590) (lf 138546787024936) (lf 12886417590) (lf 12886417590)) (node (lf 794649) (lf 108858027065380) (lf 794649) (lf 794649)) (node (lf 3490065) (lf 7674692286165279014920) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 7748569336651822268428) (lf 1409392645)) (node (lf 2214797329) (lf 1135024764781297750) (lf 7453376421863937851452) (lf 2214797329)) (node (lf 6912860231) (lf 1008926169741606964) (lf 6912860231) (lf 6912860231)) (node (lf 942187) (lf 860290895269298232) (lf 942187) (lf 942187))) (node (node (lf 9887797105876965343236) (lf 10939293748) (lf 8117504222524730900500) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 954848888546885656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523139655) (lf 74773166325768) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 936859779543466058) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 837759151358033948) (lf 990906273405468708) (lf 14161207443)) (node (lf 64324987412517) (lf 783712102170083356) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820741) (lf 860278798225293332) (lf 6241820741) (lf 6241820741)) (node (lf 139104664527037) (lf 74770012209160) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 864791194952532022) (lf 990895278289027120) (lf 1286173)) (node (lf 9224227824150619963546) (lf 119852807847976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 91265840840742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440927) (lf 8707773004689676255240) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 1098959680723779604) (lf 4764803079)) (node (lf 417827) (lf 702640711807500304) (lf 8117477227315245695044) (lf 417827)) (node (lf 5436399625) (lf 954868679756578880) (lf 5436399625) (lf 5436399625)) (node (lf 6912794663) (lf 891816086688284732) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239495) (lf 878304191582781456) (lf 846770192460890148) (lf 3154239495)) (node (lf 15839232140) (lf 95662612267032) (lf 15839232140) (lf 15839232140)) (node (lf 8191291231262545068174) (lf 936823495659749384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549875) (lf 1098992671106433104) (lf 16980549875) (lf 16980549875))) (node (node (lf 83418980840616371454885892) (lf 1135014318951071772) (lf 1098969576328527910) (lf 83418980840616371454885892)) (node (lf 30239992635415) (lf 8265006121918684200988) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 891817739512496148) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056431) (lf 7231871349203642138632) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 963877535123947578) (lf 1062960569982206000) (lf 86322065875085)) (node (lf 139101174472891) (lf 837765192095268910) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767837) (lf 909832139498405930) (lf 53332555767837) (lf 53332555767837)) (node (lf 3244331) (lf 8117234002149041668108) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 1062930883168043028) (lf 2751602697)) (node (lf 56627600613383) (lf 79169937899536) (lf 9002956974950468698186) (lf 56627600613383)) (node (lf 129207314800843) (lf 981901273039798348) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517284) (lf 891820484734795844) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 44531361882121) (lf 107212852920344) (lf 882803388063301668) (lf 44531361882121)) (node (lf 26941189333009) (lf 102259682131992) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085573265) (lf 860280996711710732) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007225) (lf 1099008066416705644) (lf 2007225) (lf 2007225))) (node (node (lf 3691175943) (lf 819750800632234030) (lf 8707745999584586399782) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 1062924286098276360) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 1008911880586788928) (lf 9002839868166017318962) (lf 8117414157133615939732)) (node (lf 1564855) (lf 7822347324439237607470) (lf 1564855) (lf 1564855)) (node (lf 139103053766813) (lf 111057050353712) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309875) (lf 936825693676109836) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 8117450174931155845132) (lf 1597575)) (node (lf 1564827) (lf 1135020366734786638) (lf 7453376419664914595896) (lf 1564827)) (node (lf 1630403) (lf 981890277923356724) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1004411580500721714) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3187075) (lf 7305793440084505690132) (lf 13624270987)) (node (lf 31338833174537) (lf 7896161305839299887120) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625501773) (lf 8265123247394833252438) (lf 59929625501773) (lf 59929625501773)) (node (lf 1958097) (lf 909835982755938374) (lf 1958097) (lf 1958097))) (node (node (lf 936836693155233928) (lf 119859854393368) (lf 1062957271447273508) (lf 936836693155233928)) (node (lf 1089973376620322978) (lf 1008926169741606936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 990896930777956364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366109) (lf 6789068426640514777096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 113262784528436) (lf 846774590507466800) (lf 3959660571)) (node (lf 67623924949035) (lf 954863182198259752) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 114355585286180) (lf 67626206978123) (lf 67626206978123)) (node (lf 3326229) (lf 7305793433487435923464) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 8117513225325939146764) (lf 4630683653)) (node (lf 6509830161) (lf 1135026963804553306) (lf 8117477222917199183932) (lf 6509830161)) (node (lf 56630687883271) (lf 927841584031563830) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 1004410481391730744) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 13086851107) (lf 9002956945263654748180) (lf 86321394720907)) (node (lf 15772115115) (lf 3489988632) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 860288693024784392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 990902975072010314) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 89620667269148) (lf 1062970465587003428) (lf 1220629)) (node (lf 64325524332597) (lf 837755296490618908) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704818709) (lf 105013292957716) (lf 5704818709) (lf 5704818709)) (node (lf 1139548161054703804) (lf 882780298319003656) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18143888187405) (lf 963877534855512118) (lf 909834881834975280) (lf 18143888187405)) (node (lf 35738222026781) (lf 1008919572671741992) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 945860936248999974) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178789) (lf 9002947931467330224136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 8707610881700160389140) (lf 9597689991)) (node (lf 29139809902597) (lf 864770297587630096) (lf 8707800059272789360708) (lf 29139809902597)) (node (lf 565257) (lf 1135012667535753280) (lf 565257) (lf 565257)) (node (lf 7181262891) (lf 1004413780195098684) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745239183) (lf 107212048007184) (lf 97859890708516) (lf 11745239183)) (node (lf 61026184060967) (lf 102258474123288) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 990866691188293640) (lf 1712209) (lf 1712209)) (node (lf 138554908754132) (lf 1062964968028889170) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85771907383428) (lf 102265520603176) (lf 6936804525309719674918) (lf 85771907383428)) (node (lf 93694038668630720082395158) (lf 963856087936237596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 909808494965243924) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023647) (lf 8707610875103090622472) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 1062963868517138480) (lf 121506572230797)) (node (lf 12953559197) (lf 1135002771930906670) (lf 12953559197) (lf 12953559197)) (node (lf 68725718556749) (lf 1004423674591936554) (lf 68725718556749) (lf 68725718556749)) (node (lf 3359023) (lf 882782497342259212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79174032212100) (lf 3260771) (lf 7231925398996240449556) (lf 79174032212100)) (node (lf 56628540137479) (lf 819734302119346192) (lf 9003002014245277368400) (lf 56628540137479)) (node (lf 1053955576127045770) (lf 1008923970718318668) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639378441399468108) (lf 1004413780731969604) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 82209907356971112272592904) (lf 13086654488) (lf 1098976173398310948) (lf 82209907356971112272592904)) (node (lf 1369129474381430824) (lf 963875879145439256) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1728595) (lf 860288693293219852) (lf 1728595) (lf 1728595)) (node (lf 8389615723) (lf 630578717843881992) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 95668450983982) (lf 9002947947960004640806) (lf 14429642899)) (node (lf 31339772813353) (lf 95662612267048) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 93464864047140) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3408135) (lf 7305712368694143107080) (lf 3408135) (lf 3408135))) (node (node (lf 270363) (lf 113260637044812) (lf 9002893911361545863218) (lf 270363)) (node (lf 96716463925156082222497824) (lf 9298167915131978907694) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139103053717661) (lf 115455096930352) (lf 139103053717661) (lf 139103053717661)) (node (lf 3424567) (lf 6789203536828359393292) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p30719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97419142c384b60b0a224c41f0891111620f8444888f107c223447f884211fa240c42109011476211851c8af7186c2bd457d8c3615f2205c3f30815189e30b86268b7718642dd45b78c3216da2dac6190b6916e630c85b88c4b185c31246298c2e18a2226c41f08994de6211937887c709141f152bb8c364aea97ec25d25f94b3e1fb92cea74b012c41a467f84b219fa2aec04d0ab94d0609383152682055a9d1c11f00ce0a3a3d1c89d0f454e8609981668f6b1ed410747d1913a1f423ffc89d0ffd4e7e122840ea73b1e7444b539b80ce4e64147444d80de11329ccc0e701c600aa9cbc5270a8214f4851451b8846146a9cac3f901be058a9c9c233077e067c0e75391846a21e40e787b1903a1ec29c7c70d076510be023842e9df31a3c32241cba71e4e440e481cb1df14e4679681c51e1d4e3e7908f05038e3e6281ac48f095240d29c6d0a70a5249929c5c7550e79146e360851aa713108c20e8564a70f06ac06181f2a70b1a1439f5383a39241e429991e48a3704f428d5381884219c432243b587ea0ed23eec8110fb94dfe099851ca6fb005c00f807ca6f7018c14853798c32186c28b431584ae0c529bbc4230266146a9bac70d07694dce211851a8f0721b43c1428d84b20a329b8c0d105c90ede1fa83b6a6df0fd438683b6a6db06b40fc536b8486032408e42f187f20bc2204c3f3048a10229b4c2ed0d2f1a5c322536784aa022c15b5365a6ca4d9c80f848f20854d9e9b29367091a40829b3c49326cb40cc81884a520354d8e250849d0916495a9b0d06b03223da2950c4190cbe4a849ad535f892a1244933535d80764d629adc25501260ada9acc649085120964368824a6af04a401e834d0a6a4af49aac79b02a91e76436879ca6a7209c3cfc8110f3d10361f9824d08194d46126840e87c70f8c207534f8ed610029a6c249081d4d2e323803325b54d2632387210cf94d1e325865d04aa022c97082b5268b1f4c3df53438d5615040938155062a4d060908798a67f1c1c3b3533d8dea1d9a99dc1910a8205523f7c0930569048644f87ee8237048410a811a8c57185c126862aa6734ce4327864b24d54ce688f864722414336151829d21994cde87282992299497e99b925f0c9a4a0299bc6470c92498299ac13d0a3d4cce2c2858d16094c2e1f5930aa663107c03480eb08994cbe04d847ca65b06bc0d5847c8fbf22bc3ef5059a0920a6482c532b90e24ca645387a88e0f1c243838644a64f092406f811ea64b43ac8a882991ee50a3e12c828ea647026c23f521384b2484a98cd1df091e474a93ac3f3072a1042929d27524be4c649295275a4ea1244247903aa4eb49d4254902ca64319b423f847b00461c3c322531f9f463ef42478fb4a63b0fcc208531b8342168a98cc497091e407226cc61d01d6136298bc09b09014c5638785110b6d4c4e3368644a6234c4492f84a720754c4625284ab20394c3e81c927d0952497243ac81910ee21d2986c249023d4c2e1208404a6131c140d383a2a60f0fd438a93058d1e1d9a981c6170bf6189a980c61907ea1c5c3b3442d809a10b297fc6dd0e814bf6360813d06414bee06f81fd8492045a0fdc1fb042207f2972c63925ca19f297cc3390a92049c0ab52f7871e0e1c61c47818f8222843c052f58d261a8a979c04902bd4bc608880cca5df04c4976c04903d6057a975c70d0ecd4ba644387c2a5cf1c7c255867ca5cb221444f887aa5c71c7c2a386d2a5c3094401c8268a5bf196c33c52dd836e055a96dc25125b30d2413452d78cba19e296ac821110f226c44352d386924b4639086d2a59f1bc40c28374905b20b444f881ea59b0064008807ea5970094008842ca593006400892c7822201fa962c64d007e152421452c38d361d9a960c6bf0e2e0c8a95fc5350252055a95ec64f069a09a295dc6f1030a15fa95cc41b0d5204a428452b782ae1e6e3e2888f0f354ad605d882d113e1e12959c6f30ecd4ac60e384ab017905a634886a282c71a4c178408782d2004c0b14085810e003c04252af8c2e18aa954c421255119fe1b5806b052119ee33f862f0cf54ab6953815ea557196c249867ca55319c4052847ea54f04bc096822ca54b1fbc44f889289b31a6426c42ef87f20bba951c61d0d3213728f6c25d23d9436e30e84d89053227c41647718ee220a241ec8911079157620e855c909f197432d90da8fa7227c3e9482b8cba4a8a3fac49323891dde3bb884e8fe31ddc3fa47738ee620aa3e6c7cd11421fc2951c8850cf94a86238877b0fb54a7e33e882d113e221294ec8a10f9915762ae842e85d70fe4175529b806a00cc017802d1fbe20d620e842c8ef71dec41a52998f9a22843ea47cb913e1f2a3ebc89b0fad4a5e439879591221e5294ac17f030600aa949c18102fa00aa207c3f3081d4a4638581af0b6d488e06882f90209484e037829088070fac20151f7894a3eea8f6c1310d6e0c82880d101244612a490b5101892e124490e426584a20992149c25906320a4a19fc33f220247dc889832923f10cfe8f6833f064e0cec87f51f7865a0d0c87a5101a20247b68f68333069243ca8f6d10b065e47da880d10123da0cdc909528f89da13bc2708a9ca51b012c218528b8092059a944c5250a6e42f27e4d287251200bc0198fc8a5134a1c78a80391df14a1e0188037007a3bea942c2410801) (ReplayFast.packedGroup 6 0x1e3441353e5828a4f92a1fc2c925e950f61238628a8770afc1db5439808a4c840155437843a047aa1ac6850d454ec612093b0a86704c40b25319a6324702a04c621252e502242dc85b10e150c640885a2a85f100ca16c1d128571ebc40c542981a6040aa13c68525e9501615c840f04220854a02489b8e0a226aa01c2ab0357067ca0141a9835206ac0155403878e500aa12c1af03f1508e3ca87b69083216c420488d8f1a2232a10cff91fe212347fa541f85720b32a0ec491238d506e3768766a8331194a0bc68d0979505635d8766a8271a341715411a822129c24a91bea823471424891d4a81f19bc161540d879a1dac201540b8462501c345c3c70d15502606882f90205501e2ee87690c4150169ee8757076d500e38183a4a8031dac9ffc40327fb1cac9fdc88310291a1e34384bea7f303849b553f780ea04129fac0cf040e4eea9f9c7c9104d4fc63ef878ea7df17bc31353ed8e0a11942d153eb81b212fa9f4c4df0c494f9e38b85baa7cb066c0e753e3818e0304015468b8e06067c1f685dd0ed208d4307886f10e2200c9948883074a0e8c0e781d10e561ca4971808b0cba1aac09380b30cf222143e981210f7a0ad418a86e50d1621f29efc2f901a24f7a9f0c04901994f7e20193b902054f7615c82ee8f6b4ca43da53db8e564f663d888aaa7af069c38283a4a7ab069c2d153d385860b429e8c0df26d54f3e031828ea69f4d3c31053cd848e17f431453cb848e4aba9e4c4df0c554f1e0d785b8a78b142c2d953c380ee04129e0c21d02314efe0d085d10e02168a9dec81111514eee1d282ab05dd4ee63cb8818a76f17f49d353b58eda100a9d9c0df27054ec63b6840310eb21d4310532b83a24cac31053af8e1616e29d6c24b0c4d4eae1c782fb07fd4ea612592ae8f4b1e9440c53a7848e189a9cdd32101014e3641f878ea7071a4c17753718d320bba9b4c68d05c94d7e9cb9382a6bb3db429e8f78a6b31ddc4115357892244629a7c72b2687220c438441187e6104299dc7dd0f754cde122931ca643017c030822ca6371de43dc487f841e21fa988c69109b54c3e380889aa60b034c08252f98d260bb2406c80d10f14b9e09e86c106454b8e39486470e554b6e1fc9368a5a7095c9a152c784b24e6a95ed397271943368669336a56300c499d52a1806e4ac2942c64725c5488e32792d29167191c97348b1a6224c3a457c49726bd22b6254935c8e131c2498248a781264a82452c3f126e122861f5934e913f09449ab489d882a4d623f7c65f0fdd226e308931a912b00f495e48918c9e4b6a447c421264121de01f92f890db010c963426184a20982202c3eb08090b8e1f882e28567095415942b784aa0ada15ac255056911d620c847490bf08f491146218c1e18821b1c3ef06c50a1e12982868507094c141428584a60a12140c25305010b961f882e488e31064238436187de0d821afc3ef06bd0e861f683a085cf0fc4173426784a2099a131c25104c50ac612a82b084d30944134431784ae0c5a40ec3eb250910061f5840087ff0fac1ff4429882a10a2283c41b0a0d110620b84408a07106c2814505883614122d1c6110b4512f630a84bc8b4318442d047b3903a1eca40dc81d1035203640e880c841f21dc10747af90ee1eba422c8771089204643b885e8f2f21dc3cb47a590ee1e92006c81100191f2640887c88f1b20443c647f990221fe23bcc86d0ef121a6436886890af21b442b478b90da1e2a428c86d10a1210e44888428fc322443f047fb913a1fea441c8a71149216e453885a9077229c41d4805914e201243ec8af10f91df6457877c90b322bc42c483f915e20fa401c8af10051ff645787fc9103223c44a4867911e219a400c88f1001219644d88649063226c41847e991361fa23c4c89b0f11215645088548fcf22843f347bd913e1ef23b7c89f0edd212644f88488ea722c43a9487f91661d4a43ec8ad0ea518e643f863890f721f431c47bd90f618e23ddc8830c711ee64408638841f1eec10747b78f72083a3d9c7bd041d1dfe3db820e8efb1ecc107405d8efe0172006c77d00191de63bc800c8eeb1dd4006476f8ede00323d4c2350c1e188443888a70f52067c0e788a50e061ca443788af10060ce41d152d984a2191c96c538f809a156421843a387da0e8a1d2c3ed074912ee30a84ba8983185426044bf8c2a12fa237c41908dd11ce20c847288db1064236450988361422944c53f25114e061fa938e885f10742174411849a10429bdc25926f54a3620e928ca6ff096c9c0537587ea4dd29adc42326fd4c2e3b6930aa66b197c9ad532d88424cb2997c421265d4c8e3609334a62f108498b52c5882a4b12970c64b25c14c0e1239302a5830974960530987da4c2298ac421264510b620e842ca523186498a416387f2058a2fbc5f725210bb61fc82ec85e70fe417944dd8c3a13722d9c6190b6510c620e84308857107421544838842120a23ec42108f911ee210847a89af187426b44d58c3a135226dc61d09b50dce1fb837286ef0fdc1bb437987ee0de228bc4230a2d0ee61fa83b887670fd41d943b187ea0ec2148c25905210c7612e831c86430974190451f8846147a28cc4230a310a2e12c828a8897107c22545838c36160a2c0c61b0b0115fe30d857e86e30fdc1b8437587ee0dd2192c25d06490c7e12e831e8647)) (q (ReplayFast.packedGroup 6 0xfd41fb82670f7e1f1c424879d02aa055c0db9529064a3b84352954f8b1e141a96ec04129be0fd41fb8549069a553c13387c70f8a1e7444086d10d4a0c9409192dd2a51553e1a6889f04a60a54aa78894aab30104a6f889f2ab215241a692c5104e208c3e4888104ce1b4414a86a91bf95566020889f0a7e10a441387c92a06099414a8e08aaab543416754f5808653d2a94c0130042033296ac42925aa19e2a7fc1f107cd37161fa83f7063e537c6b295031aea14c444f83f90c7654fc69d85651a7e0a5416d8b8099b75514020954329be227c66d837b052e53fc6b295031aea54a429886a91b8955361fa83f301920f9aa7fc89f19b60a5caa280410682099c3e288812a9a555444f8041052e0d0413387c30fd253faa93c1232a4d53fe44f829729fe03bc44f863b0d6e54fc7048de305b60c02aaac54929fe1a94368554d913e010414b834104ce1f1c3ce94df1a3604a4299952e99b75514020954329be553466d8d1b19de555caa9d5031a55336e02094df2aa65554aac955708be336aaacd50308be33a2aaad5530222537ca818225042e1d842bf8565255e5552aabc34d2a92099aaaac53f17822f142c68acaaaa7117c657811108b63582aa8c3f507ee5364704554faa9237f2aa6c89f052a551e1fb83f3072e37a2aa2d54329be0c1c44f8e871aa200f4aa395452a92099caa5c2951be1552635485352985551e1a69516a5a314d435492d0aa8b0c1ca8b554387ea0fdca30554184f60abc3de553f87ea0fe4a8a553d894a3bb2a9dcce902223b5aa9ccdcf2a6f0b6c6f8553587ea0fe433395149167197445955338b3a11caa98d4f104c554be0c98154806b54bc01a802f1a0954be664803b195554b667b950d1a1d54ae445878b2a2154a61a1834d1a91548e1fa83f92a41227ea91889eaa4f04a4770c3f507ee537c19286b71dc15496045808d1b9e543473d552387ee0fe4146552185ae0b3433382c2a677197c99d9334aa3f1f4c15b551d9de6150c773551b83de0582a64c66526292e16a648b84aa33003c00d8164aa2f0fd41fb8e9929b23852a8ac0990585544e0f882ceaa23022c05b550f891e4b7aa86c3f507f2542e33880a50585542632f8470aa0f1dbc3df8266aa0b003c41a550387ea0fdca6c47818f020992a80c61501b2083aa7fc3f507ee0c7aa7ec8510f8d53ee3bc87c6a9f301bc14554f78cca4c5a955c64b04d24ba495554f580fe53ce00c80cca9e31f0c4438678a9df02343e3878b017553b626192a8a9d7169498b54e980ca112aa73c0930cbe11caa72c08d0175538e2a086d0a9c3155c94654df87ea0fdc09e86c1064919de4438676a9bb13e408f54db82aa4e7436854d98d6e0c7aa6bc3bf1829223644680baa9ab022c05d54d380420592a5fc71b0dbd52f632e93668f131e243e14dc5a986099a6dfc521085536ee35a87350dbd2d265a08b3f07822d226dcc73b07cd36d601e81550f36099a6bcc5550266059269bc7610df1227e1fa83f707e636ec6bc8db51b720c7c97e9461297a1adc6df8d3718062e146e2889f071e52faa68c26929871b4444087c49b6b35e41fb83f329860fdc6dd83f318062e141fc8db4a99f1c6c0db83e69b6b36d45ea54cd808e20d26ddc3f707e60e5c6dd54cb8d561b42a62c6b526b536eea6283f31b765326a648383070e2b82a64cabf070a2e22a63c3f707e60e5aa62cd79297a36e41fb83f329870ca4a5f54c18dba0f9aa5fc3971b7536d617a8db4a97b0fd41fb831f28c21adc69b8dc5069a35e2a5dc4f5255d52e627c9310a96f0f2c45054b587da1c0c43e54b3a7e60992a58c25b04b20bb2a0ac6bf282952be381872aa893422c914834d220d4e660159399289152b601e8260a95702cc11881d0a953092c27d92aea94f4abc10a90daa94b086c2dd541781b2505a57acaf5169e1b7462583cf18152bd62fd8c490b2e2bd29a1c5c30e021da411a9407079e4d0aa51c78104cd528636e86f8a93f036c06e802aa7734ee420240ad815a06740e8549d833e1c0c1d1549b87b64dbaa4cc7690b861882a4bc5c108ca138c939549587be103aa14c23f09d650a2a49c5dd03a152462ee93db878e4f6aa47d2950b0152362e885cb193949e60c28582a4af1c049a7413ba6ca22bc92b84a924f104de09d81370459522e2ec85db0b822dd2a44c50b0af52aee55d85d90bba2ad255dcb0d0bb62aeaa43c50b0ac952162ec85db0ba62dbaa40c2392901520e12385fb0c5152061e5876b07161002a3fc76b0e0217349ff547d87ea06b4116547b8d3203ac26d5479900a20529dac24127694f5638293d4a8ef06b49ba547581a608c4275940728e74a5c081547181ce0a241785423a846040a079c50b0afd03c60cf83ed046203cc0e680f101ea1dfc3d1819681e71eac3d387a30efa03cc0cb54598d325162a37c22306f151b60a3822f039d51ae380872aa897512c0e75469866e3de2a33c04500fd51964218872a6db0f649b6546386124c22a30c1310639517e0c28580a6874d0c394534f8ed24d3aa2ec7550b6d516e21184210b69516607582f0a8af006c0af54558d96053c86054538f66211aa28c5b9289f087486d544da7b20742a25c7af10154f6e0cf870327b607423d4c5dd0f51512615d82eea88f08742dc544584da0dfc8a4540587a650129b8c0eb26e1510e13582a8a883) (ReplayFast.packedGroup 6 0x55411787c30fd21f1444087bf02420eec653889f0d560c5c3699285073a0e7c38e94bf1be20b7414a82fe8627192c1658e928567385444f8d5104ea049c19a803d1ca20c4c134862f0c62192c74995351b9e0e6ca56831704da1fcc3eb82b28627394470a8d51024e0cd401e85210f7e1f1c3e288490f3a22040ab815503923a341898e990c9e532a189c1270a42153474386af2a9d09d644f954b024e0cd401e8dc51d3209d47288261024e14843df87c702421e7418a81570d5e0724743854d1d1909d601e8335024e227c60287cc83e7063c0f982750625371632786ab04ce0c546b2c1210f7d1f366b287bf04ce18c431683150f9a0a0a6b2c7cb02423712602c2c52a710c4e68285671c2a354419a83f906262f741628dcf2a6e227a189cd510a8214ec74c8d8b1d1909d60f9818f0ace3594677853f0ace33ec7068cf7024e0cd43288041082a227c1fa83f707f230146078bdd062609b413387bf0f9209ea139c25304e609d498d4e69891e3492706c127066a14fc44f83f507ee0fe46028c0f1c1a2f726b2cd650a6e359429f8d6b1b1614f46ba4dcb846650ba6b2c2c51aca34ec1628dcb066a194402082cb04d237843e387c5104a220421484a51bb6532c6c58de29acb39a46b28d431c660d346f3889f07f20b6c5ee54c799d254eca7a4e699aca39a2a5fc315062e0d541ce81d1285622829a4c6ab298539a66f68e5a9c1b0ab496e4ded866e0cd46ba4d658ca201046b28ded1a86362c6b5848d0852209c3e48d489bdb38346f68e68a5bb1944020841504a609b413c95069cd30b2c7184e0d8ca201042478429104e1f2413483351b1637326b2cd650ca2010420a8e211c1a3572732c11129e935966b282cb1ae238c46f6c65100820cd46f64e5b8ca201046f6c4151bd9359632880411cb6350c6a487bf0f8e21244128429094a35ac0f887390c12166c2d28d65187b04ac61e4d498ca2010413483290dee352272dc651008210546c58dcd1c1b0cd46f6c269101e1efa6e6c651008238ac2528429104e1f2413483411b431bdc7064d8b87ea0fcc0f88cdb8e720f9a61ec6af0a1107ce0c7856703e638447288d4d1a060104328833507221f1c4128c3d1cda336c44e848f2aaa396a6bec45f1989336e29f8d4c987b01043288e111a9a0cd41c887bf082a54d46e6880f0a6615142a48e651cd236ec737480f913e094c1fa83f707f230146078bdd062655021c8c89f04ce0a546f641f3831e159c10b821f0722341467d8cef03e60104328832f04d21efc3e4880e97df0e6ca968cf7024e10541fb83f907e607241e383bf1a3e30346928735187a2fbc189827a981b123c32d867c84f7227c12983f507f209ea407c127082a293c4078c0d07362f7c67b4c0d882a227c12983f507f22f5c13c876f0112548a5efc89f04a60fd41fc83f306260efc5ec827b84f609e43dd876f0cb20224161480f8a7e2d121c8c18f0ace203c6a885671c2a0cbc44f83f507f20e446e7839b2a6e2f5a1c8c127007a0cbc44f875b2a1a54d4a9f8e7b1d26196431d8df10832192c14a82690f7e1f143e4812110022f7c39f86f71c76064c1aa839097bf227c12983f90dbe3a6435587210f760c5413d8bde97ab0b6c69f487f8ca20104a8695351aba35c4134848f0f8e2094214480f87ea203c5ea8d43065e303c1cd887e97ab194402083f5042e087c1f98347181e306c1df83c104d22d1461987c703ee17f43ce8c310b2e0562407c80f0a7e350a407c32f101e14fc43fc651008234eca8695352a7e35746b886590c76123c13487c3110e4d2433e94bf1ae9203e197839b07ea109c60642df8242203a16ec89f07d20b7416f887e967b19d4167418f8ace063c6c74ad58b3a30ba0c7c18f298e361a0c7ccf3031e2cf456a83f507e614dc1f381f11b492cf659e8d8295ab360c56a8b3d9b160c9c44f835507ee0fcc60183fd1b012b566c1889f06aa0fdc1fc85371b4a1ce46d7832d058a2f5496e8d7c949f0fd41fb83f31802300c1df8b3c831f360c44f835519e60fdc0c78d3115aa30146c1818f19e634c456a8a4f06f61d8437c889f06aa15546d086af02560c543fb88512a9d2b5644f835507ea0fdc1fc83f3064e0cb46c58daf03d60f9c1628d7d1b020b6c36e8be2949f227c1aa83f715b9063e6c18cf3031e227c1aa8d8103260fdc1fc83f315d62b5417c8a4e831f360c44f835507ee336c0888d81196a0a6c0c78ac09b8b0a0c31a831499b736043b286a31b060cac44f835507ee0fe4a9a8d7d05b62f522b3ccdb1b8a159c67946cd87ea0fe41f98be907822f922b3d4df1b42363c1fa83f707e60c74a30831f0246008469886a50c761adc6d785672a4e0f9c0f882cb0d9a369438f8daaaa4f36bc6d08d8f1a621c6c366c533059636aca9388970d99549e2998851104a1424962859b091e4c5c6cd456787ea18ec1fc82c31afa36bc6d08d8f1a6214cc44f8d8b0696159c96ec2db1b01159e1fa83f907e62f745eb8bd90ace0f041df8bdf0bfe2cd2770c7cb0509371666d8dc50c9a363a6e2ccdb07ea0fdca6c8dae99b70c1c66d86510c9e545a66dd5432a8a336c6e295532a8a550c66d8dc519de537c68d80412aae227c14a8cf89b8b371444f955925ba549c77082952aa1549e1fa83f7068e0c74a8195291cde0b2c0f8953d1de53b8629f95270082))) (q (q (ReplayFast.packedGroup 6 0x2cfc1348f9d0f8e0b1c3ce8f6502ae05549b387ef037e06e40b780d7041e202c35084731f7e122c6a146ad8c5e197c59f8f65058e3e72239c6ad0d5e0e8a1f4c0471a763f1c1f4848b0d423efa1f4c011008e3d340268f31066a3e0c1a38f9d06823e4469d8fc7011a0944094842b0a4200b4009800f08e60fa4317863117aa350c3c24bd5805a011c69d8fc7011a2f5405b471d8a0e15ac2b6871c97ab1a845ea8fbe9a8720a442484710a0e12d42b684491f6511ce0468ce919da1efc3e387d310521e2c05d80b7036e071c0778fc50e760b1c7b2865f26ce1fbc238847307320b6425a859b063a0f9c0da80ed06ce101c11643e9866a3e0c6748ced04ca1a6ca0a8f7907d20a547b04d3b808e01347988f4d005a003c04684970c9604a432d8251083619e444288290ede0e7c25a844908723eca68dc65b29e134561918399074e52f47b24cf799ee055a681d2b725c133de28488490f31336e2238f40998b12d425b8ca988923d02610c399074e3ce419c8316982b112c7924c118ada3c92604c61f0c1530161a581c5257d3006a61889497df54445eac0f91ef12cfe1a381c5256e09a256fc66508fd2b563388480949f18dc23a487f8cb6125c33c4879811a125c05b48778c0206bc305480f874e0c8a3f9d2bb06410e7e046865b073d0c4e12883128fe31f2444a47d986964b440e288970f3a4afa3e7c6a929c51ed61b282908e3b112c7d943e986820c841b28f90873f125c238439186ca0c821acc8530f3e05521abd35525c10c4ea7e889485bb1bc493c42b3808209a2143c08d0cb6125c94f847084eb00e40198f0683e704ac19783171aca09a20e4c03d0736049c15b87d90fa61fc43df83170c6209a20ddc28506021fa43e7400799f6001c19486f719fd0626328804104c9035614a8264800f03542aa8d1b02561abc0038d03015a085c31385211a3e194402082690f7e1f1c4248825187a141c21485c10b1e2ba206ac0071a0602b468f80d52a5a14dc72d40d59a3e1d6c10f84630b72531468d852b15a902b61fa83f303de336a003c6f70082194413487bf0fa604843e38825015a03540c48cf704b654b441487cb113e33fc1aa829703920c5431b86350d4a1abc1438d1b000e108c0dd41c984b6227c005800902560a1c68d863308461ad40ddd35b0b3611cc322848f0cce34920c4c39b266a343c29b85251a3e346c35a81418b4a4d6a06ac0410ca209a43df81210f8e20940568415101e010432884292a5a123c2428d250d423452056c5210aaa156c2148d1b1a3e1abc095848d062e0e6ca96408f831e159c0f9852104ea0104328808f01aa02b467d8cef1a060cd409382690f7e1f1c3e187c902421e74443815703922fbc68f83170a9a1abc68d40ad831202b419783351a9902b60c48651008214840568d4d0722049c3e3879d02ae06dc22f845b198a399473040ad831219440208521113e09a43e3879d02820d540dd812702ae1bdc05641bb913e14841fa83f906b1062632880411a8638441a382690f8e1e74290822507ea1d841f98189039238ac2a68e270afe04a40dd8c110b1e05520ddc3c7077e1b746114189831236820a0c3f5042e087c1fb83f30375035632880410a420c4c16e80d51c6609a43e387c50f3a22040a041bb949e300460181f70bfe0f0460441418282384429081bb078e1b520ddce111a86148410b821f07e605640dd8b4103ee17ec0e0c597184106ee1e086d4828338446a1852107ea085c10f83f3181606ec0a08159167e07dc2fd8597182505066a183f502822b7a0ddc157079a1b5206ac65100821054290889f07ea0fa41fc83f3056635d47378ca9024e09a43df87c70f921e744128157085206dc0e481c10376293c7768357073e302c5eb83cd25ba305406a85f90f66304c43c84ed0eda18821cfc1b7149e0e6c5ef8de28567227c1fa83f9056635341acc87f1a760e6c5ea8bd685671aac32880410566530c1c842b3824e1aac3288041056609a216ec3130ca2010467d8cef1a0634ac09382690d560ace3df87c70f8a04843ce8881062e21dc1e386d2831314840c98158815b06dc22f845b197e3994724408f831e09d4328804103e614842b3808f19f633bc0938335015a34ac159879b04d102b619a839e811f063c13a81f30ace0b2c162865100821054290889f04a608943b082dd0626023c6a18d3b1ae235d432e86ab04d21efc3e387bd104a195c2148d570936123c6b08d5d0136130c23e80f30889023e16e8313058a0eec3288041082a148444f825307d20d64093839f1bc632a477982690f7e1f1c3ce882502ae055421481b7045e129424d94c700aa06243b7808f01221ed4056439f8ca201049a4826886b30c4c32880410a42227c1298e311c662254aa487c71c4e209421484a50936123c7158e231c42169499784c308a2386a189cded1a860d3471942dd8a42362c18982dd1ae20cd471842dd8ca2010416e8429104e1f241ac8d491a850b7616e8359866a3732189c6510082148413487c70f3a209421482dd0566049c6e68e3085bb35ac2528d70856714841fa83f302ae06dca60427583e614840c78567113e0fd41f98e151a0a354401e8335024e09d41ab835905660c4c1658e9304d21f1c3ce8157036e0b74a608e9885bb00f42b38e15024e0cd468282c51b9e09a43e3879d02ae) (ReplayFast.packedGroup 6 0x2340df8853109a1ddc3ee87f9106209f47a586470cb60e7c12b825304aa3ccc79a836518420c7212bc4b5001a095c31c427d858e3cd412a93350fde3cdc1cc82db063a0d9479941bf808e013478a81290d5206fa0bcc047009a3c5409486a90a42004400781791e9609f4428877b0a12141c2cd856b09023d0c1cf856d096a336a13ec04702f23d2c32386a90a42225c3684257887a32a20bcc047009a3c540948cb519721aa4290802d002205e47a1847f0902166c28488530f3e4afc0aa81c71e9216ac0c98691087505e60bc8047009a3c5409486a9005a095c79e8c050f3221240df4257808e1fdc3ed804d1e2a04a43548521005a003c1638f3504aa1fbc79b82d905b63ccc12b88530f3e05540c98f3b05160d4c1b283151e71095e023804d1e2a04a40df4179808e013478a81290d5221440df40d7831a193c215852101ae0d3412886a91801054602d828481af063432786a908561484023804d005a035c23994d081af063432786a908561484023804d005a035c78f834329a1035e026804701ae063432786a908561484016800f02f209943df884902a2141a06bc18d008e0134016800f025604a478e80d70f7e095a13bc6912679095e327826906863c7c13281799e360a543da8f1681af0044026804700ba04a40c6864f04a21aa4215800f083620a442480d71e5e05e42408f270cb60e7c3de84b5089210dc79241798d521484023804d001e166c28181518ad6112c60840d782520134023818d085605441a183491e4204ac005804d008e3c7c3e98cb3195e3c7400980d70d761afc96141518c9e1aa4290802d29a1035e163832306423c6478d839906ca0ac416d8f1680bb0634354842b0a42011c026802d0026196431d805d025604a478e8f150c9e035c3df87c50fa62204368834906463c841cc83a726ce3c6206bc64f0c7609a41a183211e3e0d9478b8265052a3c6a02ec42b031a05e431d86590d521484023804d005a004c007841b00ba3c5479382510c9e023406b87bf04d211cc1a4834306460c847908f1f07320e9c1b28f191e2e4d9c132933b0fb609dc3bc40d78cb2106c42487bd0ede141c2b5843f18290176215818d02f219643548521008e003c02e833901ae3d0c04681bf109a212441888930da2191c7a586a11e8a122c662847081af0634327842b00ba0ce412b86a90a42300202ec04700ba035c0a887f102a2193c1a686a90a4222643684151808e017406b81790cb21aa4016800f08363d2c7a1808d037e214c425884d0f3e003442a8831180a3cf413e8f4907d21cec3308663196a32e429083570b3605440c9843ba67a3cea0a8c151036e166430f860686af196423a84b5089210e47a0427d811a1254a9941bf8a42011c00783e90a0d035e12882551e96199c79a405d82f218ec023802d0026003c27f86470fb2017406b82511e863cd479c8f3d092e0e9c19292bb07d2281a06bc6470cb21aa420d81bf01ae1ef20dfc05d005a191c3ec863b008e004c3df88951e6a3ce44078f3c81af00b40bc86a90a42011c007841b1092141c2b5844b01ae1dbc21f8f41069a163c1ab40d7811a10ec7d6405d805a191c3ec86590d52148420d825501ae01743de40d78116095401686470c7619643548521008e004c00787bf112a035c79c405d811609543e9936700ba0ad20bcc63b0cb21aa42908047009a00b4009800f0cca19c444d81bf1e2a3d2c79a81290c8e095404580d78d5a1c7202ec41b10921dbc284850702f2035c13e843f2612201402e489b913606fe290864f001e004c016804d008e06fc35494d09137003c009802d009a011c29081bf0ce2199432c86a908363c547a58f351e7204a4323825501161ab415a82d907d2141c42987770ff2003431c831504fa0d4c1458f3287d315ac2b683e88d5b196420d87db0fae21443bc887b0a0e15ac21f83e8837f06fc239c473066e0ce478a44739e3a0d3479c41bf8ce2199431d86a908360c8c190839907ea06fc78a8f4b1e6a04a41a28255011652f479d87db06ca21443bc8f330a0e016c2b583e988963d020dfc66d0cd20d341a18cb3267a3c7a0c6c047009a004c0088f311e9a33b467483e91f721ab47e3818d0f7e4b8419a83411f063e440df86690cda4cf20dfcce919da11fc240869125824cf20c6c047005a013479881291e9a10ac29086ad1f8e192c59f8f9d07d23ee400980110fa621240c683351f0606fc240859b0a121a9468a41bf8c7619c41918f65073252f20c6c8490fa6011c016804d1e6204a47a6842b0a421ab47e3864b167e0fa47dc825119ce33ac008841b1a060d5c0df81b9038e06345ea84810ce23d9404594bd268e1dbc06b820f0f66202c4308473113614225eac5210b36163c28246ad808e0fa47dc8f4d009a3cc4094842b0a4200b400980110cca12042cd86ad0fa621242848c3d0c6e18c43528f83167e3e741638f650e3b4d9c1cc83228d5b10ac008804707d23ee4332848115be3d340268f31025233a4676802d002a004c20e86ad066a3e0c96086450d764b0a356c79919d233b4290815702aa071c7e285ab0d22064c99e8f9087d3011c0268f3102523d342158521005a003c69d8fc707d21ab43c2879902ae07147ce82c70d423d947df848b17dd1ab609488490d5a18c438e46ad8836023409482510ede1f4c3568ce719d6)) (q (ReplayFast.packedGroup 6 0x13b42738b028e5b177c365872ca047128c244849b24b64c54811538da79e4e8a43ac76d0472176443a948094f329dc53c84e314f91ff69c680fe87431ff41d040ed8042006c076550783de39ba1d0c80306be0b6c1d05501830a0de29c8c5db016640e27a6d3910c4139be737913b20aa0ce487d41ff83fe3d32a7ec2110b6d2476121891ca9c705fc28e54c784360de2898c5db226153163b6913190ea2072732ce65226153062f785b8a947528c03d54bf808210a2a5cd2a7030d4406880900d200a123c80454b388a23ebaa4ec65708815256247889ca92706141bb4ee19dc21efa33bc6770f854a5e94b80fe82a3195c0a8548d8fce1f0413248a184660f34450546b826e14723c4c0392a221e24132524f83425134a354fb1a49e3ec42288fa8a49f117c22c924e88e7051c0cb41ff88e63cc419a8f8283a7074c0ff81d4a8ff00f413247a98ed21ea2a32d44100de1a64224545f80d60a42799c2a705363cca898d12920a60ce487c511fa5ce0de27f4d11f1fd21244898545580c2160aa29d45308c2116c79f5453a232117c7a2513f83660ee205cc0b92262447c246913ea88301bc1474f4d88e63d32a18c0110032020aa17c67f04595086031806106f14a6619c90c6850b4a64142512588a244927a0d4211e7e11447a0542188b2117c88a541980de1122a09c1ef274d50460f78086a81b088c08b512f84924c7288ec1370a3d02f63c58878817302e488e8493222d02e624784a5225d000e05e80030171501e06f82eaa7ff4ffc88b84971fbd4ffe254848f1fc54fee108821d022d4fce0328448862f1aac09383168177055c00580baa7db049c6c5478180661e026f2c76b1bc91fe629a87f8a7bf192ca9841f38d5e07ca0e4c33103914cee20c933aa73352c49cc40078ace001a59fc039167d06fe24781bea4af170c92b53c1846a524a9ddc23d27bd4eae2f194548f530f143d452d386724b4a3ecc6510fb137162e28dc4a73b00e413247dd80761f72975c3f525d530363248c0ca6f30fc4a8053678b8a52329a4c0d928314d1e0d393eca68b08dc9d54dbb8a9a36ea21ec5210879226e2f0889a84eb010413a5323878e527296ec23328194b5611a9406915b105445647ef84aa1fba44ac251112920763b6881ca5a31554a6252c181c252e22fbc6190bed4afe108821d02394ade95b92bf13c20efc4aa52bf87820f3449b52b7939227ec1e3893aa53f286c2708a0c9b8714d46e1528f811649e632e82b4a0e316942404fc58de2517a7d6c24529293e762f8943c9ecb026404a82ee897f1884a3284be9e870084009811303d2033279cc1af0b6d3cd61a083451e993cbe3ae87570d863be2793c21b042607d278ec6610c893c66034822c9e2f4a3c78b8a9509d231ca78bc4f309ce2a32776c0d309d612ea591cecd193a16545914ecd8b22165c58d40dd848603741164e6f9cde0cd41a692069cdf42ec19b90829ccb399419b833521553996840834d240539865ca8591171d1e0614c878100f5001e0038d049977227c14c82951975396ea0a8322923b1874070822c9237246c48e8644948f08cc11e8239148d3926432884c9c6738cc252848f247d38ce919849324592d1e1de83bf168d0d3e184834e9c4f42dc89b834d24fd388e1f0934c9c431a543224e1b8eae436a708c24d0c4d1f6602087d89c1b1d5c39e4ded849613ec08e4de58b9a1c04a35947f115207fca184dd5833208749dd443d8a52150429f8e9d087a3a2a6e2c1a11b89373611a81ce9b8b08d40e84dc3807a0d343fc4da19d9a1e7c6f24d8b8d560c526bac34d067236126b5c6b50a3d0a4e1498b6c9ac3155c2184d5784a222549a287ee9823186c30e8c109a9b003c218479b8f36340a6a4d5111ba9350e30b861d09f934ee021809925e1345609485292a5d340e01e815499d3095416d87ee99cf339c194833b1c25339e71c832f1c1d336e2a6843c83770b6c0dd4cc58042059a657c02102bd32a605382d0987b04c40af4c218e76181a60ac429288202ea3bdc1ef0c2e18642ad877a8877153c21d4c119af611346cc4c058c361874a82844698031ce436f4befa8a612f25eac04500c6020a574cdc3089a3ab2503c43d0a4a3b7244dc6170c32172c2eb8c8290a31adc098832285671944159480f802200840db815e900b1cd430347f98d52146495f47f7822213f23f8c11709f91f7624884288fb310a49f982b28f3f186430e8799814a19c4241477b8e7218123a4c6b706451c762c58ae88d771d2431046ad8c3618642174639808252cc2144519a73a1b4a283c0d9282511c630d861918fa170c640443fa7f61ca221dc61b0c3210ea21ec6b526f110ee0998518885f108c991441b869a099a1f4c6190c3a0d9e332847a86af019422342b18ed21cb2149cb6f0b862daa13ec71703660eda12bc76b0e024ffa0dfc65b0c924b520c6d411284105e67e59071092241ba06bc06f089501762a8842e808f08449e0402d81ae011c0268f15031a10ac02e8179068a3cec1a58f3d08e604a465a8cb90d5214840098011001e13fc2b1802d1e8611fc240859b0b5a17d42d585f30a12214c3ee81bf07320e9c79a808b05623cdc9b882db1e660d941498320837f0c741f3836906ce101c11684d10ecd00b6023804d1e2a05e41a28f3b06963cf423981290d5200b4009800f0836) (ReplayFast.packedGroup 6 0xec45681bf104e3ee489987c91761589e117823114a1588e34984112c4a4aa4b11562585da0bbc033961cac4740d452b8b29010a2ad403b8f131f72588601d8595037d587e9a884110d2607c416294f305da58761ca8290a3a3104437b961925ea13ec8e880851ef14746b0c92f509ea117c8e48835001e112422c91d0ac371acc3588766ac331a84315543fa62e1c5433883b6a7870bec11e84e927854da606c93689bdb4ecc27d943f1bd9585e346826d114958563738644ac274d3416293b2a77308f49dc511f8de2447ab08c5f90c494ee69dc8104ac1f008c240560d8aee01b4225560b8dd216026f6c0df1bd9582631d851d00361122b03c0d705e21a642225605802a00740404d6b8ad235ac2b04c47878a0f2c6235603847a100ab00c6b50a2d579eaf391c523d2152483a55ff8102017c03284daabfb019404055fb809a10c221fc3cb0ed610fca4055f98dba17fc3a255f79eea124c7b8511f830a3f1495d9441223d57d605382d282b309b48a541538eae1a8a002c159000a054aa7dc25105320154a7d826097630a8ca494ba3883e19125abcb2717620f1c5d14b47968e2d5a6e1c64f1b8557460f695d0ab8f19d4ae3554f8dda553aa60c70b29814fae34693eaa927192c9ce4f398e1e3ce2a3bc6f129250f761ee947697bf0f0c5ef4bef8c2a2fba13bc61d04ed51560329454a4a71324224521da4a640ce819849b0946122480d500da01a487424d84a32009487680584a924314036913921d093a4032af9c0130036020aaf8c2a924b31f4440b5033a066122c24e9258a06740842429032a57b005400e8082a17f4af49cb853f0a4a42faaf7c485235d1e963d283feabdb219441055eb8b9e176c64c4fe39fca12147f155e9807e010482a55e7abce41e42a1906eabcf151c2a291c8abcb1a7c08d55e381be045aaf0c5891795577e77f845f1fe144265638bab070a2e6a7afcf5f2212577c7a54f5fabc2577c14b8f5eabc33e3c14c9166abbf0a9414f90d2abbb150c214550981265422aedc5290a764a0a85ec5410a72149c85e531b80b64c6aaeccbb50b1a2b1aaebc2a51e9d575632791eaaba744e4247912a8da71aac36955d18092153c9d055cf8d521b4aae6d5cb08c2116c7b655cb9ee6117c8e0478180aa1e02ae4d5cb2b9a57247a255cd853e0a9486755cba2ca441c14c8f8cab930a5c7ad55998d825662ae3c649267157168d491ab08a63da28e7d1c7239e114c7bb55bb8912126c8df4ab3ab762acaabbc5c518ed2ace5599576ab871d74a9f8444ab8308e449055bf834217146e641198426088c08c55bdab7a1264243922cab7b48fc2429232ab772acc11c8233157156e615c81ad07b20edaadbc5cd11c54e8e381819f274556d605382cca7474e8c39555b38846005c20e80292b63057c2b0480da5aa20340d5451381e6181a0d8c1b10a254ef6288860aa4431244910434f8ff60d3a9b2c669098a11ea624c7650ec619ac1618c49013a08b2995c5f30e7922be11f932a82774d9409d88af0956129c92c48e38ed60f049a393bd295d237e47184e311bd4cae05985db26551e8603a83a182e21c0c184819707421e82ad7c595183556b6232902cab57096c16655a9aa160b42a01c80328052d661e183c516b14f1e2f893c6ab4f010c06641d5828e0752ad2c099059d568e0f893a6ab430d1c85d559f845e55ee0a3957aab3b176ca5551318eda44c294bd2970c41566ea9492f2950f2a142708a86ab3304f428e55978bde1cf2acac3e7059d564e27484ef18a9527602d949cab23010c03f44bf8ed212faac7c1471e5156361088628ab1753cc22455898266157aac3c01500460332a79c00f29e554c63ab875d2a61496e914908b0696484258ad25b162a138458555858cb64f7aabdc309289531ae18485dd2af53126050957c93430d344d04b5796ae31241e38c6a8a27144c2dd55838d6e0c82453c39b114d144e2dc85130c1556063ab82c5076a55f2559c241046a08ec559557f8eca1d8c956557d8cd60b0aaaac2430192045aa06c2132819523e85690b9091e4282629d53d291d304e4f584e113cd2d4e1de83c907962d4a5a8c2132aa92d1e5a38c5316a20f3c609557b828e512aabcc2d105ae0f641615577960208bc5ab55698d6e55a2aadc25b05a107561e4955b28560752abac5e50ba2320aab9c233079250b4aad557187720f9aab7c66908fd55b604b8095045955ae0348448a86f0844a1b5569aa721592630cc6109da139c62a4c6198c2138462e556793f2279c27189eaa27f096c12e89f3227e2722aa9c2132aa54e369c68378aacb01840c3556382922e3a79cc5f51e71558639b86deaabf3d6c15190ceaabb0074224555b84660f2420055598be24eb2948c5f325210f460e781cd09421254a0b42df85be0f42aabc37506e6060414755558446047aaa9c223023955461e180f0aa9f14342bf554b8422103a9ecc5e327b1552612c825d06e5512e99183c7033e512aaa2c6b70df13ce62888f38aa831434a9fc57f0af6060c224553d8846107c2bd553b830a0de495d953984ba108c3608644aa6f010c041553580da0de2a99c25b04b2501a898c241079244c27b0c29505463d82a71c58129c615ea420d34710824d22a98c5bb0436160aa97c14b1655549e136905aaa471c040d093d98e524e8e9ec81cea4b7)))) (q (q (q (ReplayFast.packedGroup 6 0x31d2893c57909be4abc10a84790c4a17b40d1842b2c524e5a6b3d6290a4210c40268539224e16942a085271acd58b629c9126ac5314f429c85271d1e16947444caf802232ba2bcc5792c4a533422a8461199d586628a86ed2a7d15e62bc844927e658629acce2109aa329e23b86448af315e423c93590a16329c215962588aa116c73b4ca78af211e49ac85150a16108c0d1860f194e11dc2d2842b0c8a283451584272265329e9ac857908f2142c21584df26b215e42ba84790846116ca52869121b60384653860d0ece5814389561fa9d252922bcc57926b34d6422594e92c33003c41a94a588c2116c6654e1b8436088c70d85ba8af311e426f94c50af21d743ab84cd294a15fa2bcc4df298a107c23c860f154e088c86d85790b561c4c00a8921106a157c2ca8a2a8af3137ca628aa70af218341128766ac1f087426785baa98b15f42bd82230eba136a23cd4c52c1e183ca6286110c26327c23c86e90afe586409f85650c1e184426f8c83274a53342778119155558662309619085a533465856198c1e5314308845b08c211e43098c9f0dd215fc0c1856519960114041560f8c22183cb0c54c5a98a2a6e308861309be4ea454d54c589be11e49fec6e90afe084c9575313a7fa100263ed60f0c892a9e374857e95372a9c2778c7c88f311e498884df08461844306861327524abc10b8a9b0d221ae486d84db298a13bc63e8a0b2625531630686b90846184430988ed154e4c4e2ba93130ecd2a6e30a861118e213bc54d531189be085495744798c2a18443078c95288e587c308860f0c26327c98885750c2a32542218a3b0846068c26f90db190613bc55594c50c8a199423c96251932143c015845b2c5258ae9d294cd023558a674a84610946332c0218d06ac4b1484213935b2c4710ac2a08d52a98b18443078c830c26327c306850d0d7a326421584272989587e308860f0c26327c51d8615192a108c710850d2c333264ac6c595163d4c4630786110c2a325426f93110c1e184430a94471929534686d944781c22aac2778c8289af135426b8757288d513e2d985b50eae513a9f3c1b327cd53166538766a98323bc2778a0ca96317bcac694c0a85f54c426a47138e1e1c4c32253978d22436a6e0cddd1b820b6c70153598c2a184c3078c7f192613bc9608aa8a69713bc54f527b8eba13342c15271802a009c0b04cc580223312935c6ed0c894746025809b019944ce29c8e8ea24f15046b650e78cca1912828c6150c22024c32f84749edf3f0c7b78e48a08b4d2c7295035850e1b2c9704fb98c2a18447dc4fc98a920d3400241418a9e0502724c6110c1e3f22281c6110c261aa428145e78c22184c354852d0bce392428145e78c22183c38f852d0bcd3fae04d802a9f8f184430985310d523f1c44e4fc98e3e179a7e3d3590a053f0e30a86110cb611b27dcc08d08dd068e0d1845b1d35068ea6681a29eff071c2f445058c22184c09485049efb11bc7b7c82910c53d2e099802a9e8f019404141a388c233aa048c7d301220adc0d1876e862b1abc18a40d58ca2035256ac241298921e636b8e208fd70fdc37587668f831a0c32240a5814a2b5217fc2ff069a0cdc83f46d1846e051c05981d30f561eb43d18795032e082c07f45af94b601d455f430380f201dc52642ffa0a20ce487b40e7a82a0c7a03dc4511edd00b63498411049a16bc9a8940507c252eca46862b0d421e0c03d861707e6039c41a80131cb6384421585ed0a42152c41a938f274a533420882d90c2e0fec1f9933d0e321a9401686470c9e449c22c8f4a805b3f243e082ff1df600b47a342ff9f921f0443c82ff0fd6220436884591cc90bfe181807705fd21e622c90e68f831f043f645af857a5892073cfad26a20f843498411049a38443c1861707e621e433f8f7d0c1216bc11680e72c3916be2d7933c9efb104433f8fad280a3844126861707e617b4b1282bb05d208b40da812f026e15924b5c29106da1d9a43cc6931f5a4d44a0283e108223844a54878300f652c430b83f310f218241ca933d010a504438785a7272e191418f896b1346239c03b81fe90f34d44a54869305da0b1412694bb280a0f84208948d1c221e0c03d82d90c2e17b429083fb07e64cf404287190d4a50547a0864f04ea1fb419b87e7206a117c8d047ed8c9e53423f3cf7f08a23df23f2d42f02c5038e00c80e30522058a3e0c1ff069a0cdc81a90688d731af435c87668f0f1bb43b386bd0b051e0e37b84108287152c215407b8f0e4744349961925ea13d427d948d24e201ec8a08143010a3f1a0a1c2d907f6194481a407b882e104416c83fb24d653349d28fc3208a58942168057005e03d495490c324f64504046825105460bfc3f287ed0fce1dbc3c187c100f6050ca5647879f7219d497a84f523a2104434982d907f6587c8909625299a4e9421692a91f863fac7e4913301ea21e418187e70f0d587e7dc867525ea13ec8e882d907f6192c81a80851f873eac9d2842b106a3c4c0168fc30a96384281ac03320693ee633a92f509ea13ec1268fb90c4d5236224956b00de058a81ac2a3291a0bfa7dcd61f23a2104434994051f5a589415592a92c4658a481a8a83010a2bdc03a8f130b2a3ee2b14d0350b7a4d441dd84110c2e0fcc0cf933d010a1bec1d2880b0f5e589c0e881cf1f72053c0a48ae29f73) (ReplayFast.packedGroup 6 0x1140b246db870609b48a446958cba19f2319cb5d18f6177463c436786ce36a220bc25326350fa630d861d08890d9e1f48e91274a0d9a1f4c3e90db633821f4c3670c2e18743fb869486cf348c1b38e9107d200e420b80ef1a4608ac10c86331dd61a8408e4633895222b40df88271d821e343cf95111bbd105e6a186951d210d9e1b394cd19c10fa6290853d140e3bc21b3c3671d822a7c30c861d259611f21b3c3671de2193c69183e9054638121f4c08d08322a6c01c825104ca1b6c3df8e910ede18cc2168d6e86cf01c4691803904a208ac30b82190c3a381408b82a301ea2ba4756841706ce3b0404686db1d220fa405b848b09fa3b4a1f4ca9b0f0a1dbc319855d1add0d9e30c861d0f3e0fa46ef87890c960d9c7754ae9980a2a7e36d8e909537186c30e805500ae2ba21f4c6190c3a0fa423e8eeb002212a441a8e908db7186c30e8453088a3ab2358c6170c3a1fda34ac61d1da6113c22e8ead27e63382319c129024e38bc3568edc8a1304a429a86a90a1118be01684fc8b6f012c066408b81160a162db862f0c5a0a1415a45b784ca16dc3df86330fa60ad22dbcee104c915e61ef81f6869f0d3c403451584264c7226bc6e90af5134636c864488f3090c06481f883473c0478983371df5011e23c81a3008e133e2ab842a808f137c31280468413010c7f5404788f210ac30782090c2a184c6498611192a068c26f850b0aae3c5ca6693a50232011ca2e80f2899b18ec36f4479841252949f996248887513439442098346137c2218a9b041211e435a86b1099a133c70d857e899f068c308860f0db23262266c1a308f21ad4104860d09be359c26694c488f3137c10484cf09ae11e454d84430346183430784d1002a28ac2858557298a3d1ca5244d78846108420f942e89a338849ac87130c8a11dc86d8229224e1d9a267c47904122a6c22181a30c22183430784df147a326451d854d1c421914374857f0446089486d866d0ecd11e61048a9b03461844306860f09be133c51d84d108f213346b3857902d111e610481a309be11e435a94c488f3137c3088a9b0c1e133c51d82090886326426881a3298a15442bc84791905134654d84cf0c22110c3078c9903461b6454d84cf0c1e184451d8a3d1c42183c2678a9b0c22137ca6844cf84122a6c22181a30c1e137c267944f09ae1ad428585751456134487390da89a31a545d144cf84122a6c22181a30c1a183c28a821d04521344267961b21ce1d542db850b1456563228ac4771536068c30784df0a2a1acc38586db04b6096450694c114864ecc4c4936b12a217946e046db8842191228ac60d0346082436d84770842191454d84430c1e145451546db8d6a16dc10d821f24f6586a28ac2090c1a142c2db821b043e49ec28a42099536110c0d186110c26183c26f8c9f146a28cc64b8209153e328436d870b1c42329ca284a9f8412110c54d860f0c26325c3088c9f153e2dc451a8a331e7206bc9804409872a1022980c7130c8a11dc2dc4a9f89be068c348871b1536183c3098a33146a06dc54f87c10d453296a56803d024e4d52104c4431536183c3098c970c22327c2f985f519422dc410483cf186908260d18a9b0886183c3098c970c22327c2f985f50d222a7c5b88c7f1942155c2de8a330d8a1d3c10482050e961ca445487af03a21274251848b1d2a15e473e4a9f8c26183c5b88ca10c22327c30686b12c3630d498083f3079e0f9c6524a9ba7d24c4454f85ed15352a7e98884430c26137c9a593a9153d4d2e3098443262231d4077934aa623137c9578215042e4c449f484430c1a13bc9fe9447140a280c348962ea88f4fa498893fd09de110c3088c76a7fb068c26f93fca6234fa40d184df26224ff62a693fca623110c308860d09be4abc9d48213042a085cb188aa089a706cc38b83b483ab0e2c0ea444388861484215961f2c49110e2698443262218443079446a6234c4422144d38886085426f92af088608a430681a309a6586c070860f09be439c89384d5084253049ac558d8842137c9ac51278eaa15d4b0750e781c208a4111860d09be1d9c873841f0c1e530438950e78b0616c426a44d38886088c3ae84d30b0111e623c8e8f09363ba223cc499093e3a52221c1a30c22183c26f847921ce1d7422186b50afe084c957958c88871d74a9e86950a42538c2219127086200545d15127a24e3882873c4790346183426f90db1ace148421590e70cea137c0b451278c22183c26f8015147652949d4807ea1cf1084873866518f9439e2908e950a7e14946b9935b1dbd15e621090e688f314840d1860d0c1e137c34890db084211dc21585791ace19149bf825905e6109c6e88dbd08f2262416d8df29acf586c35a91268af3137c26d844321b611dc21081a30c1a183c2bc8d670c8a58bc893c6b1044a15fa6b3c60f002a2834a54807f294915e621086b50b4a19143128a0c8a2b1ba43b344798c4a16949fe41a389be068c23c8579255e0854b1485151ace4e5a28ad6290af2137c9578217042a084c23c86250bda4ea4893860d2c6213bc5028a030a2958c647388e50a2b58bc3ae8e210a2a15fab17c7130ece436c3768ca6ac5315e426f92af042611e431285ed224e582c9f9842b2949449e26f85790c2a184c9d49127153213bc63751278af211e426f86250bda4ea430991272696)) (q (ReplayFast.packedGroup 6 0x299a330c6610cc61d9a5bfcbab05f22dfa69dc96111960be44ac4d239712296c17c8b789a0b1bc4a9d4cf796b22bd2670c3c524ad3326ade9243245e129c8094cc58dd65282653c48121b5328655b813d2575143e2878c4b82fe2a9a602c3e705ad2f7e06682d68daf1b5c3224bd78c760c8a5bed45925512dee1e78c4a969f429c29c90a496971bac1bc4a8996960bdc17a8a8896972fac17d8a709693182c30385a50ac906c60d8860694a718ec5294b3f85f60bd45364b3581c2036c23f4b1b8186331257ed5a505ad2be60068afc95d31a141674a9b81c21a4454d4ae5a97613d410a90db0cca05a255bc6f12a012a7e8d3833520f1098e131912094b31694acc4a53857a4b6a503c66d0b56120204fc09f098e11f248bc5f1010d2456148828d00ce0bba489c45923f5243641a800f115f130c224485b8b4a1472407c33706920d3483e480990120cd41a391f89013427419790868373034c30a881710321e8c3cb820f032e06e407e48078bca4f6c0e886750f4e500c16741d1833e0f1c0e847f78ba2493a3fac2db251d1fbe5a48b5316b22d3a3eac1ef1b711f362d292d08f7b1c6c1f3427f87ea0fcc1f341218242094c35581270f7a1dbc13f8d8a8f77186ca0d4747814e4f02372c4f925511b8ea0a83248b471aa409494da840704a459f83470c6233da083c0451e9504060808203020d0d8644f8cb5053a36021afc76b034217446e542e78b821194157c62110b6168a105c48f0fe900361578b19001a294c58284f10416103c205821905ce2b941578b191f5a2adc58285db1596003452983f3122a246437a869f010a4cfc03b8b1b0c160f3c7cc42e7855e2c640068a5309e2082c2058ae51f5a021c56586f7010a01dc7df8f9706963ca2157cacb001a09340428a53005a2b6417b807724ea2bbc136828d1e9d082e7d68ab707c20f4c58d8ae50f522be2100c4f1115d05de1f0840a82eb50647e240df867243c2006c2e715ca2b2c06f82ab04923eb455b89171226082c1e7934d07a649d498e8af915de0dec0cf870306120e8c40388030ffe228c9d98ad9055a09b4157836106be1d1c37186e5040205dc0ba92e30f76512c0a6800c81bf037c3e5c24924e9037e06f82e79c462c6a105cfad156e179458240dfa25e0dec9a68aef1f5a2adc1e98af915ca06ac184880710121ffc3f08acb04162b6401680df1632137c3d4420b84da0d7c1b0820b0ea20b9a06fc69301be0bc49bd93268db703ac35c946a8d9b0a5c14c8f688d5f575c8a446678c760c8caab42fda1d60bf47ed462da3923ff424e91e0877f279c4f2802a86ab2434485802a862b128424f902086230bf49ab912a85fb122c24e9116850b1994240428385ea1b6a003c00719e50a06a5c822c84f709ec802900b090a402213dc27b2432122c90b427b893a488213cc49b0fed098e17f91ff066a429a130c4651bc907ce7e2944128ed0546375837480ab13d4a1e403583e637c402a8a0707ea0fe45be8055006a159c70a8df1140e0fdc1fc8b7b06122de201ac055006a32a2095c4c327e502d607a80b680ab363c6f880551a0a02d407a8cc903e604ac1fc83f52a1639ec01a8e93113e524c3df87cb105205441cf8e75096a4fca05ac0b503e737c444f82951b1d04ae1fc83f52a1639ec01a8e9300aa341424b8df1113e0fdc1f9812b05ea09b461c412b87f20fd4a858e7b006a3a4c02a8d05092e196c6c780bd8c9653c4a4940b580aa34141fc83f52a1639ec01a8e931b1e524c01c808b817a1f1a02ac0351d260fe41fa950b1cf6196c20c8df1113e029c16285671ca2363c0478e15052a192c19782630f7e1f2409080550116124c2448e8d1d0207b469d8cc90066574474386af04f5022e6f8889f052a029c2b38e15065e00d49ef8e9280ab37c444f8d8f052a0b1472880a70ace385419780351d26192c13187c3110e0fe41fa950b1cf6196c02a86cd0cf901566f8889f1b1e0a541628e51014e159c70a832f006a3a4c32582630f7e1f2c3e4808f07f20fd4a858e7b0832124c2448e8d1d0207b469d8cc900aa00cc14095d11d0e04ac0f98bdf166900d601a8df107ea0fe46c7808b140e199c16482c31a0a02d41a4832f2a2d02d66c780390042227c14a82610f7e1f1c3c582851c2a09e440780b484f704ac13d8314816b363c01c83f907ea281ca858e7b011a02d407780f5259a332213cc3f907ea281ca858e7b011a10641dd889f04a6085c1fb83f31aa24e1c0e28127016a1dbc17c82791695022e6c7803507ea0fe40458dcf2a16199c1648e7b0586341420c808d1a0a00e40108df1113e0a541428e15065e0a0c13087cd0f7e00243e58280850b0fd41fb831c850734146f883f507f20cbc5eb889f052a00e41978261062253ec664828301de4b32141c7c30fd21f1c3c582fd077e02d2045cd8f07760fd41fc82ab059a029c2b38e1507360cbc5eb40359be2227c72882c71b9e281c1418cc900aa0a741658d05006a022c6c742839be239441638a071b9e227c1658d051b1e0a1401c82951cf61fbc3ea87d3253a1efc132862d0c9e0a0c74c95170dee0d5471d4285aa1a029c6c780392a4a227c114821707f237c45038295050a016c73a93f309863a0408e80f914b10a166e7889f140e0a541424a9b89f2436a503c89f05b6373a3fbc4251162127424c90428f13) (ReplayFast.packedGroup 6 0x18f4207840b0422085410c945b02c61c644b5420184622524297850113c6274c4ef92570402276c0cc945a8a5f13c42728a1c8a0325242808a1d14421c0c6c74501833e02cc1188421040229142f280b10e0640c43d38465100628f46ea945a840302cc20e841f0842108c2ed8201206240fc80f90290ed211942b68525148228e451786e92911072e2098675129228044a081cb1426501401689cf141e1c0c1e384eb1b1d072e4a089670052007c012801707c24df41aa815f00e6072a209c41d084204ec4a0841d084204ec45f8413005a4bd450784df280a273c25684b1142512f610a938289731a4c31786a289634b543d4868a895b0f8416b43dd93620c244ab8029002e249c0af8171028e0e04aa8906887af0f5caa59374834b254c4988939129e08fc67040ab8d2625244f588db0842108c4f381a513964f9c4fa8465015610e4059893d07b2507a055c94913d602ac4fc81a513960f744f3842308424f9c4fa8465004a107400b841f019a4f742fd95b9044627b43aa858313e2140421392548873107420f8421204a114480d43dd93ce108c21093e713ea119446d84e507ba12b421c902c895b009400b93a701990f7605380b3127a091c9b641a5815627e44a489eb034a0f744fe88db13ce139474c84ad127a0f94981852e887310742108438895b279c012841d002e10840db80cd08731a8409d43dd834a02ac4fc88db129227ac4f38025002e108438193a7127a033411880b30bca0f1c05890310f4e11944018dd528b627d20d2c0ab13f2236c4a489eb13ce0b9c4fe8e8103490b9e46d89e7004a107400b84210bfa17bc2fc893d019a27d44f680b308ca109c80d41a58b7a0fb44a489eb01a6185420f842108461c0c0d2893d033e0f1c05887a7100621643be934702d627d46ea85bb0eaa160c4f88173121106962de83ed129227ac27280d30c2a107c2118e9313ea11949a381a710ba21843d9884302d612ec2be8438816302cc0e840ab816225244f580ab0972187c46d89e709ca007c00b841f09fa258c04080771f5d02ae1ee85bd11b625244f589e709ca08fc0d289fd0ed218844378423084202ac4fa93e71396034c30a84bf296a0b9c21cc43513e10b9e370953c834b02ac4fa861907ba0fe438585f30ece27b4374858513e102c605589f507ba16f446d823f129227ac4f384e501a6009400b842108461aec05884af05ce1da40d242e791b625244f589e709ca0f742de80d3047e1aec05884af0c424a5c437883f08a63bb20d2c9fd0bee17cc06689ed0a4a40ba058c94913d6236c06989e709ca08fc1ee85bd0d7602ac4fa861f083a108405380b3127a17d44f680b10cea3b4a058c427095902ae1ee85bd11b608fc4a489eb13ce139406988bb0826119476086750d7612c425680ab01621a144fe876929321c04437887105ce20fc42c8883034a3bb425e85a10e4a194c34486a90c9a1ee421c87788d7720e441e883f10e61aec25e4ed389fa4872760c61f129213f497a43dd8c3e25244f584fd11b6279c2728025002e1084a4b89f507ba24f406693909d5b053c36593d89b8b27d44cb83cf1b893a664f388db004a005c21093cd296224f406689f5016656b2749c5f107b93a464fc858b13aa27c2746c3c7295d3a0611b890892931a6420f842101d613720fbc52f129207da4eac6e92a7925262c885951245151634884d48a5f07dc014801f083a005c9d693a7119201fc47b816100ea15142978fa70a663cb2297c52f0a563c8a2a2c41d08463cac7e085451f490f760d7945a83ef25240fb8211035a06bc4ea8a291d1a3a4c1ee8a2d081e27b43428e8087bb3a340fb81af145206b44ea8e9113da0f8c51783dd078a268a748c1f71d1a3a4c0d78a29035a3a444ea4e93883a108409d8a049d233a443428a2e9d230f041ee4e8d83ee06bc51481ad13aa08740cc93a7145a4e7c4f68e8d0192239a746c76d04821c147468a1709d60b9c5024e8d883e108434884dc9d0f50a49f885069d0319d45178a050b9a238c02a8a169cf7163473d86e9144939ee2c6953d144926f607592a283ef07dc4d143dd883a10842e19017246648fc16ec491140907de16e8a2f0052005c1ee83cb13da09140b281f687bb0f749d38a2c87bb190416e86df145e516c51485c32492170c01480170842108c888834d02ca39ea16ed45b14521904014801705ba26f419083dd13aa0c2448c8165070207dc122824713da28b41de881d28f24c2216ec41f08460b745128029002e24640b281f7048e16345164e7ba12642642ce90969ceb0e543758375042649d2728d3ff1fd138ee1e687ee96a71fbc5a994d69c5f2ee42cb8ac686630cc41a4880886630cc482b833320950cc6198834b21fd386e5ca8597157d144e289860a9c2b0bfc0424b3f967e2fa417b8a849c0b1ae428e4b7f96fe29826f8c2350b8a3d326f2c3c1295d2dae2e085db0ba62daa6efc0e109f204726e7d431058537061d582d09b73023c01a8da9895212447614d8f8bba08d49a74d8b8dd253a21d5c66f07560b0a17fc2ff09f24fca6b7cb830b2e2af26a8c5d90ba62f1a17fc065083e354435193f329d2038417f4d518d224fca17fca9b0cca0bfa4b4c96912ca174c4b842ffaa6e4af4aa9811d0c8a2a9c10b86bd0f75098e17f82629a870194a9b4b9987160e045cc46638b26))) (q (q (ReplayFast.packedGroup 6 0xf244d848c9883e108421192370ada48f22d0c1b70052107400b84230dba16823d1d35102f51aee232930e816f27543d180b7144a163c48c40b78052005c35d80b6839f10842119393039e275c9f38a3090830a8c14a8f50839f08cc0d081ce816f02dc37b93888f73051ca93443f92ae28e40a388ba8827108421193e70bea0f9a1f6c6410c7a246c5188a390e0210fa05bc7b90f46190431e88411192246c320802906460e9c1cc841f07da104c46880b711be23c447a88d7200e0d047e848f5883e10848548341243d23c68c8834120c5237e20e841f242a0d0484f40b7803e107400b841f0842414c88a912321b23f8401f808d0922197c15b87db0f1602dc077807f1e81234620e84230ada234446f84512235237e20e842108460d047ea90a3215e235c83243ed8c8200a419183a707321074210842307da237c2b69277208244f48ce88d724c9237e20e841f084249b481592512252466c46bc08d092200e4328865f11e210a21f6c41d083e108446f88d70c9e0d0c90f900723220fb490a48f1aa3e207a46bc41d083e108488a912321b2235c7f048df883a1084211856d11a20d0c88d912d1fce437446bc64d07db1f741f6881e91a310742118451243523263dc841f0846235c46888bf0ab6236c1a188c891b7107c21192090ada480a46bc8410c8218f448d48d1883e108c45d88bf068223268f8856d23e922fe20f842321fa15b487c4841907a4e24362858f108122ee20f8423210a15b484048418f720eec2de864100521084211884106420c8c66293e7147228c4380843f02f60f544a58147045e548c3b48411146921063dc841d108243dc8f791ff0682104c83f48418f720eec420894b260607bc2fa8a35141228c411d85ff147222ec7ff8fcd06823f7245dc49d0952495a420c029002e107c0db814702be1144840483d83de17da41cc6eb0df11ee64ea89a70f5b163c47f47a38a4200a420e801708461e8ca8d90be8f4714843208c008e4b08843b346bb83de057a209c55b08250dce37583728d1706b41d8468983e24bc231cc6510c71194e71d8b528bef00a400b815e8b43057c2b24583a6061b7a297c14706a9104e01480172a350fb63e9933485cf159439c856083ef1d5437c41a58b8221020bdce9107da27f42098e9102f60fb44fe819705ce27aa0bdc1a507da27f4342817a834b0fb44fe8025002e03341f28685034a57e44f641a587da27f40db83e5034a14840fb44b383de159221cc41f084215121f6ce91087224f425985fb07d912ce21c93a7127910e62c184392952236a21cc4230842160c21c819713d614bc9f389cb015625f406c867513ce179411880b309ca02c43d387ad107e1e5441e93eb01fe114c2594583887219d44f385e5083e108421189f90b421da411a92c111b602cc27893db0c42272c43893e72652371221cc41f0872160c96085a193f208d43b489e70bca02ac4be8421084627acab3862110de21c441f932911064d24a0b89f527ce272c0e884971d19160e21c89f9046a1da44f385e5036e1c6c012841d002e108421188db019a13c409d86210c0e21c49f393290162272a297c9f513ce1794055897d096a1194987885d1086304c9a4443993ce06dc012841d002e108421c921d0a0352a40664439815625f40cb89eb01b2279c2f281b7004a107400b841f0842108c26f84fb11b6033411880b3027610e423289f527ce17b44e589ed0162109c3d690190f2a116407f4197883e108434884f509a902ae055852f132e02ac297894913d616844fc84e70156065c280852f127a108c210858327ce27d40d089fd0e0216844fc8769079e08d475689ed0ba23d349a1813f0d8a4e222c1c5830b4337b405545838156065c280852f139627f449e894913f2559c3d4452f8492103c00b8249003e49d41489407058a020c97d45018156388c74880ab0827092c31385f907db27b42ca8908834b17f4748419781563eb46f68e9082f71074210813b13cd02ae055817b034a065a1eec80f101106961a981a51f5a24aa0d2cfad003e0a440b18215263a005c32080290642104c49888f726fa057c03986f703fd065e0bd80ab0c8200a4a0283231cea3eb449a417b8156069420985bd12921904014841f084608c4280940502f6065c19183dd0a5e26ec4c789b50c2a034c1e2814707da067c0e787a70efa05ac0b9857d137d0f7673a89c6832f05eca028413129200a43208353064a06dc0cb8a2113c618541ee419782e208c42de858313260f3c0a38381032e074c05989ce832f1eac3d18075032d160e0b883ef046216f40cf83c72af6267c30a80d30efa1e9ca55899a82f7104c4a4817b01a624420bdd405082605ec481852f8c8200a41918e7482f72524297940502f6067c482452f8c2a24420bdd40507de08c4493890502f6083c4059323061223fa0bdc6410c7a107c211816b02f615f448d4501815606dc012801707c21a145ef4413882600b44784413803e3eb4464841311ea05dc1f0840f042a58740b144138826501446b87a911a1104e4a488de834b02ac0d28e1111e23eb446285932b66239a0d2c0ab1f5a0692100d27d24ba123c93941a58156009400b80cd0349072e2c688f6834b104c0e586850cea2524a028693005a14bc28083bb058e08049c18957043a516c0d245018d2650141fc8641003e) (ReplayFast.packedGroup 6 0xf8e1ca825d04b214541b8427384e60f8c4964273836e009c00a88fb02be09ca186c5bd0bba38444c44273803e25e412e825904e60e544bb897512b20c240a3904b20b60a54834427384ba09641b9897712ea0e04184814720f5007e12e825b003e24b44ba8273028e23ea185c25d1012444a139c25d04b6007c1e993810762084410e822107660c2c4c5871104b2086c3aa837912ee24b44ba83cf083e261c2e8827286170fcc00a92ac84e725d445a825d0046096400a9099213a41f4827905d140e3584186830b12fe424c847846708d22564020865104e51c464968975079e0974013801511f6057c0a3880f209d107e0d9841e8d5f1abc292852921111abe846853f2435038607094dc8d3b07b4320c09b27c106ee02b8657053a06ea31ec69d2c3514062808a330b0e28aa280c5910b16288a25dc5010976116ca5945f787962d922d0c0170e221c54322458992e601dc479452f866e1fb2280c4bb1f3e11547d144bb88b2118422f924c888714f42939262887f14e429b852324c910e62e585e30bae328a211caf519ee10861e38c22883f097412d871707711076119823111b11036ac395aa87db16ec2da870b0c15080e10183cb07922dba101cc33079a2d120e2c1c504050f567fa91bf0952475a196ca4707fd0a2e36686ae839f1bac1bb41cb8e1a0f6c9c241a5a3ce082c8ea41979c66490491a848d248d05ee27181a4816f088c26e40299092224cae7402584860324af1401f87aa1a2a00bc9d5003e237c0128a35274e007c014841d002e108cad888df004a252c31e86411236007c014841d002e108c512816102924a2485285232145009600f80252b661eb2012c01f274e240a00fc9d50516162c00f89d512060a2a00fc01f2952009405b817a804b009400b85fb019905ee4ea832d051502de4ea828b0b0e52a40cb801f014e009400b80cd036e07c40f485fb1d264f2c20780b70396239c26f817b08ca034c21a823d039e12ec22f87fc85170a2c1f6801f004a005c28043ed8516007c0f887a3003e190431e891b083e07b420683ed0b2a28921f6c5bd0bea4e244d386c507d91036206841f887228e4210841f146910864a5863d0c82246c11c801f014e16f43b684208873252c31e8641123608e400f80a70b7a1dac210c1d5134d107e00f8025002e4edc28040ab8ed64ee200fc41f0156007c481441f8b1602aa209c43527d5102616b82d107a60b0a00fc01f01550cb62c38a04839f107420f8421084624220e5ca170bf6251205bc94f0bf617da00fc41f0842065ca5487ad0bf617b400f858f11ee247c48888c5086a11940599024803f00a400f8025002e163c1aa40ab93aa10fc05b81cb14720eec2de80ab146a17ec2f6894b141228c40cb81a114321194987886129521ec4a5588ea815702ac05b81cb039e05ec1208a39077616f420e8423134e104c51883ed0d8a0cb419c8565296e07bc40c894b0f5e56fa0e7c1cb14720eec320863d123620f44d393890d8a073c1ef894a839f08ec3b485bd0842108c0a3952314624f9c4eb8a09033e1c0c3d493a30946110a0e5c41d08461ce441e8564816f02dc4a585bd039605ec0e785a11471073e320863d079a269c48d8147290250ac0e742dd879a51b4a1594808517235c51a41cb91ae4d4451a40b7815616f420685fb0bea28e451a8a091462269c45d8421079610e450c84e308ca2b54194910c815702dc4ea82dd0396252c21f8a090bf628d42068a390b7a190431e89a7123602ac1e5843910ea138c50c40ab8c8200a400f841d084202ac0bd8985081226fc190828b12da09b48ac915b09223fb221fca250c8218f42ca891a881b190431e85ff276e24c20e5c2dd087e072c014801f004a005c507858d06a9072e16e843f0b121ee405b82dd087e10340e588c90b1a246405b82dd087e10340e587b9119216343dc80b705ba10fc20681cb11fe1904014852f064210240bd83cb124d14be45f852f0692156c46d48c9948a26b41e588bba73e05ea3dcc2dd087e072c2ff89228397072c4a9443f887e1eb62c78587123117de2c38a28887f17ec2c788f6881b2324478849112090b764ea80b7084223d416e840d144a17e42f68a09147228c421f81971432119480880b3295223aa21fc3cf134d10360db86410052007c31e80170a4217dc21f80ab02f626142068395123605844b68291134e26fc19087b88bef1484014841d002e24ac49a8167211d10fe1e489a685bb23d40db80b70052107400b842305ba10fc2fb817b079a0f244d18167136242fc39a82d68bef06dc3208029002e10343d681670a5e0e54190452f91760d1c45f443f85ba23d40db89d5016e17e4468817b081a10fc1e787ac887f19040148017072a249c4d8815f064210fa16ec0b70052007c0128017119223c4482849105ba17dc2ad899b0a5e107c211893885bb06dc482893505ba232249cd0910ada425a49ac029002e108c290892b0a4a059c84b49238b1228b473d89188b1316142c489229263289451a8593123524ae20e84230a5214fc9184909a4aa15b492545f7883a108c2b281b70bed241620e841f084648c42b6922a91eb275447a8a351207163c4914439884210e454d88ea887325244c282f92762137c21c48f593aa237a478c41f0846403c2b6901491bf162c46bc6410c7a165c48d48d1879a)) (q (ReplayFast.packedGroup 6 0x3f60ac88bf003e03f44b089fb127627dc12f821d05ee56ac06488d884bf17644f2421d917e27ec3b4825b059a06e600f80a70192279446c80d1047e067627894730c4103f60ac80fd12aa290cad580a70eda007c0648a1111e613c49dd40fd917e0564103801f04b21dac0dc8819102a1e5c441819d043a56ac053825f019209bc47780d1047a03f48a5829921c509be00f8027003a008c00a82410bb2237406880fd00e60d5212fc9510bb224fa10ec8cd12e1081e00f82d905ea34ecad580c9125106e620193b52b8106763b581590392096c0ce8b3d0e55067600f825b0e06257c4ee893705ea4ec4166819b8192273427888d482b3072445f801f049e06dc95b8159043a06e4103819f033a066c4e4895f1172277415882f50bba205c40c8813102a1fec3d787df11060b543a686ff0dfa0b94171826d04e209bc15b89b30fb61f5c45a877910f60dec4c8825f0d9205341a842d58ed6007c12e825b11c61ca433a86c505aa029c0e9813f061506e645f81c9036e4adc0ac821d004e00540dc880b103222a415889c913ee1c0c99187690bba1ca42068995066e0ec2206c33913290ac600f825b0ed608cc96e82f52b560b3c4af8971014e19d4a4841b98f5e22fc0e481b7256e056410e825b037227dcada93c083731ebc12e825b081a4b7440a8883037227742ee93c11b9a029c09f82d50cea0ac4362830b9322203c18590f483731ebc0dc840d803e0bd4ad5874712e106e60dc85dd0bca28321d8c15f209d0dc630a883f296a1df42b984c0843b06dca54840c83734b7440a88830ed6067c12d8de51192372a0acc8bf039206dc95b89e102b2067c45f89fb12e6007c17a825b043a06e4521421da95223cc4b9801f117e27ec17a960500ee3daa0dcc76d2b6a372a0acc19f0b7a05644e281b91486176c50841b9917e27ec0dc8a1f09ea18920dcc25d04b22adc51b823312e6007c17a83f1043a137c314821304960dc4479892506f64d1403981730371087600f80d90d1a0fc412e8259282e2fbc423816b103622ec1b84159917e27ec4b9801f05ea09640ac41c9839225cc46b89c504ba096c1d881ad12aa007c13688bf13f60bd412c914b079226ba0e4c25d04b60ec40d688bf043a072449d83cb125d1c46a7b914e876700eca6a41c9803e22fc12e825b076206b410e83b311ae1c44136841f079a0f3c4f985d111b60b3420f89f3003e09640e494f711ce45e48a982f711b22a6c4f2846513d1239e30394a92b0d072620f839904ba096412d90d322ba45148c088df22f6197c049933503921f4c82f87bf271e0acc8bb48df802e190c31f8c7c8e2326dc1e68932876725841e68928843b22fc00f83b3043a09b438843b384ba096c1d881ad07661bec46b841f003e26dc4e0895d12660bd411985d111bd087612c88d7117e1c4410e837f072e457a388c25d04b60ec40d6841f12c225bc494876b04661c4246fc35f1192500210ec25d04b60ec40d6892f002e096412d825d076206b410e83b30eae1bec20f88bf003e190c31f88db11be45bc47189f313ca181c63e916b08ca27a427a90da91c70bd4119940091bf107c2f285d11415236e12d8b3c917f4d3445f48d784ba096412d83b307621d54a6348d1848a5092466c5d912c9232633a95f4918b007412c801521c6452c03e82991ed522fe7d6840c91770dec1ff47fd814e1ff245ac25d04b20dca2b7c56f11d122ae3d4897290eb097412d91a30736461a41ec9f7120e16344f7481da1f6441c19590549013147c2b147f78fee28ec4a885cb14551fde3fb894d0b7e251a3fbc5c50bae289a3dcc07700f2230a3d1c8e10166250a2c1c6430b051c561e089908bf70f04b01401f803e13ee12c825b25f10636011863f002a13d441a847f0319007e00f897b04b617ec496823309f61c544c5876b079a0b3438880a7130e25fc20f880712f11c5627d830c8e23096c16782cd0cea029c3fb44fb92fe17ec3d180170f721c444c484fb275a17ec496864304ba009c31f80150d0a17e439c85ef02d2260c0b3843112ea261c63e851d1302053c1318465216614c485747118e2217ec496801f12f61db4404898b0f5a1a144bc955b12ea067c05387152ae520262fd871b0f451ee62fd95870f721e8a3fec6752ab51e8e4c5892d003e25d41f387a3083e261a3dcc6852ab51c462fd892d0b7a176c2f2898913164eb42fec6852b0e556a2fdc5fd131217ec345c5bd274d17f62fd85bd0bfa25fc2ec85c11316261c342870b0e8517f62fd83e50e22262a2fdc51512f2007c4bd85fb07760f944c589750ed61c542fe88cd048603246ef955b130219d46f2897f1156238c40d8987103a55644c445fd8e2a1c0c00f897b0ed61a2c40a88830e521b2c4c19303131213cc56a45fb8a2a25e400f897b04b609cc466823d0bf626243b6897f09e218844388883059e19d43428de5131517ee00b897f003e25ec321863f002a4e9c2fd85fd0be2260c218898b130e31f41e084ef084e48bc91684f508ca26023d6c25d04b60f6c9c0430b827e0ce418547a3803e25ec0d085d105ba23ea38ac01f12f60e2c47d47118bb225fa345c01f12f6520447d451584ba096c1ec868a88d3029caad4273819256aa00fc01f04e6262a233c3e1061b096c574401f803e3eb4496401f92ea23ec11783e312ee007c4bc830d2af5) (q (ReplayFast.packedGroup 6 0x97412c89f71436270c3b58ab72c0628cc40c88450825087602a83bb003e08744fb8a1b0ed6580c40987df0ae625c210ec01f00aa0eec10e93b5276220642ec8797108a217c4ff82ad88b24faa10ec05513d208741ec89c8843b007c346819d0ed208fc30780d107e2097412c825b12c209b42b99143228e0e7410e41d1839a090400f88d905ea232a0e6c3df00a902461f2805480b3067c1188615003e034402a83bb07e2093c08194230f1e1e443ef8803107e4ca428393692646505c0e881cd055a016418785d10bca05343ba883129cd01fe0488023002a197c03f46a7848234ec17a88d88cbf1a14139c0cd2ab501fe048807e8483007c16c82f71a7501fe00f825900fe2674467818d07c62634b02895b04da0bdc03b8f4e831b007c3468615125e08c44d7805507760fc41f389950732107c17c876b25ba26a440c8813102a1c042e88257102221143ef887d11061ca432393bf27d6141c32a86a704e501fe32182410dbe007400a8449031a18942ab807f0975090612e82411cde0636ac386a12ab505e622981fe8123015400a83e50b06024446e88cf106a504c12e8263084e4c0c472409180aa0f942c183df012226540bc955b0d42015412e9507287905e6ad180548123007c02a82f90122568c02a83e5142218fc011847f07be187caad86a11f3a05e2048c01f05f208f431f802308fe01541ec83bb0ed64eecb0180a71032204c40a8797108a1f7c401888310be00bc048899d13a2556c4ff876b00aa0eec33a872d0dda28542de818d29050246053805507b206dc1dd801f049e505c9f5850726d21064049865f00b6556c33a88ff139a2664a6a87030f0a02443b7830f074523fe00f94170ed601541dd9349092a52bca0089d90df64f1a47dc06d1e3123de5e58597159923d647a93b7179523d636e8bc10b262b321a7c34f28c523c6889833921e922d6074802a855f528436e933d116a38320aac1a1046a0aba045c665106a003c008844b0902232438992c2801303d4019808b17610006000800902a923ae2d087130369239e2f68627042603ca471c04d0266154c0b248df8d6a15449b948db84b24accb0d86d78cde191200bc0170dad235e00b8a52820f005c08344d1802e1342104c0170411233600b8c7c8e27005c38948c9802e49aa0d4c0170351231600b961490f3005c43c47c1802e1f0245fc0171c4122ee00b8f2e916b005c78e48a9802e4e62448c017293d1a5e00b869690f7005ca1c4875802e4f8a423c017258d205e00b8ef8901f005c99f4707802e1c1a403c01725251fee00b92948057005c0154645802e19123ebc6bd0b4e147a3d7c017256619bc26847538e3e19ea06fc0df21bd1d3602a87ad07ca24da3a3c03d0a5f1aac297472584ba09641a692988e2b125c25491708e23007c12c826d06fe432237fc6ff12020e344c646ff870e0dfc47e421f843e1c9237ec25d04b22d2a221c53908851aee2e686ba8ddb1dac6f2468980861a22329c3fb0ca50cc61dd833086bf0f341af427989be09e2366c2950d9918b630d8d668c531c2c99540d5808203522fdc0d3278515ce17b961689830264ac044b78dda55021b0ccbb06c1103601c8890878b011c6b143b1808e3a0a1aec04719ad0d6e0238ed086a3011c712430d808e3762185c0471b3d0bfe0238d1685fb011c76a42e5808e3ada171c0471d9d0b560238ed8859b011c75242b1878e4e8a0eac23903a909ce12a933a84e31784af5426f8a82576a130c3bd16b1097e14590c521c20a7c79b41798cea01541dd8179148627dc50d8261147505e602a8643004e0054a1e94830b0607bc218851d26be05e417e89a10c59092e14c807d1ec50906013801502bd08763f187e1041e0d6c3a9420787fe0dec1b94055861a01520e4c2070bba0722103c94d0b8625420e4c5d1147506e62e8946c833b1bec3808703227d066e40987df10320fc4068823d114a0d7410741598ed6580c96e88c681fb011c7314055917e072402a80fd13f627240ac83c513290566ad588bf12c2118c00f801d04b2056417b88d9153627a40cd90cb05463d5417f886d22d212dc8b6419b803e096c16d829521ad056612d82cf2b5622fc4f286a1274a57bc8da40fd80aa118c0e488bf003e096412d80fd05ea0564ad582cf01924adc54d914b21c60a643508f6b236a4e949f991af2362121425b89fe82b303f40e4801f05ea096c16788c502b206744f088f309de007c17a86a110e905661e5871481fb072445f801f07e20b6412e825904b625cc4af821d0ed603f469d88cb229637bc8c1919f01a208f42fd82e1073a2064409820f296a05ac1ad86e106f2257207ed5ab014e1dac0648965125208cc4034055839222fc0ac80fd00aa24ec45f8961003e09cc46c82f704b2096c0cd4055917e096412d820700aa4adc10e8273033756ac16796050d423e7446f871121d20a647b84055917e081c011863f00aa092c8d994bb08fd015645f820704b656ac16791b3299253dcac385f100a903f60ac81c9117e03f40dc82070336290c1e089dc833706e40cd819d0bb227841de89ae833b28441e089cc833706e445f92b704b609cc166876d0482007c053819d0782066ca0488d4833b007c4798a1101a2067210ec9730782257a0dcc8bf256e096c4b089fb13ee1da412f82cd003e03240dc82f711b1) (ReplayFast.packedGroup 6 0x24c0f583e503fe05662c487b900aa0eec00f82d9119625944b08d3b02b106364b8859711f1062e25591c682cf020412e8027002a07fc0e6815e82b313c42ec93b082ab0d3483d414d8dd21be2081c1a10371024e02a8023002a0f7c066409184ba0512040c0930102024402a801f11960bd446c83e307be0f4c23388d31186231c46a88f3045e31aa049c0810122015400f823f05ee09041f183df07a6119c4ae88f91252257c635897281230164048801f11de0bdc4b8409189ea0532040c0910102232c00e801507c6257403e88f907021bdc03a8f688103007412c801501020f8c37b828b0dfe4382048c25d003a096400a809101021bdc0498373020626da049c6f70125024602c8091119625843628055077605544b9876b2c06205444181590cea1c9c380870312de107c4af4159803e01541dd815882ab01541dd873702d213d44b893b10dba25a2048c4df012201640a6c0550c86008c31f869102d2558431292af0bda08546534103803e0964a22409189be016412c80150d221bdcaff809104be02c627988ca81270964145838921c1024602c869112e20244049838913ed024e4b888ef00b20054aff80770dee3da2048c97100b21a4412c80150dee0f8c4e195ff05161c4202cc0590122024c0588102828b3cdca348f668163137c058862b13d102c601184df004e007400a84e50c560efa049c0930122007c17c805909be01543218027002a0f9408194831f3a50f42c18431029a14740f7935e8127024402c81030122007c17c80b10126016401380152b0e05140a6815513fe1e8c487815f028e3f2a0aac4df004e0074011801509ca0d54b088625142216f42f682dd0342282a0a6ca0309ca28520a2c01f05f2009c00a8521029e059c12e904920d20ca419b906b0dee2a7a058c09101620162081c10313fe13ac506410389ca13c450d40938122024c02c40b19286139449f40af8462179405840a98ba201541dd835f0ffa095a049c99d09ca2662048c8cf0122015404983d311a9024e04983e311a5024e465801f04ba007412c801504da0c248a390c700fa2102048c8e100b2024c47780a9119e145446a88d9012223cc470805909be18fc00a94831f3a160c472843111ba23b436590232b6d02a6463841d11b202a4463809111e61dac00f88e101b20164023805507760fc4011863f08fe237427188ef118602bc47285ed11da1aec0d0885d10c2210c3d8881b0f660f440c58400815f561c46e85bd118e23cc00a8521029210c43049033083e19d415888d48153238402c84df11ba138c31288ee8123238402c84df01222394b0888ef0127138c46e409191c2016426f8055004e008c31f80150a4211fc46e843109c623bc9e694b1118e561c0b088ed118605242f0903308ca1cec858407fa9ce20a4415405ba0f241a419b904880b301541dd801f00fe024402c809300b627744a8841f07a61eb41188a3b13ee290c4d5870105f20c3c0e494010cea066a02dc01f01a201541dd823f028a0534081846707a626444e889e10d1a177496a84bf10de21c43ef883f2652505c9f2895f05ee51d49b480a9015e22e400f824f00b61de43ed93350a0e0bdc4af4103847e183c00f80d100aa0eec1f888bd13d22724346841f0f5a27cc4fd818d0342171496a8769033a040c92b414d80aa0eec00f82f9276217742ed85c5139a107c3d68a3e828b01541dd801f126e1d3420f83d312aa24ec0e482f92761040e25f934310de05546f8865b10fa1b24081409380b2024403f88c711de024c46a41038d8e1c94235814d028a195420b4093883e23b42e281a100aa0eec1e987ad11b223cc467876d15aa4d0c1a28df080b3024403f80550776007c1f881d100b2231c47088ef046a067c049861501b223649da93b1103216f42ee85c50bae211410788f311da2394a0b93eb0ae21c2c23193c511d101660e880910046005402c820708ce09cc02a83bb0cea040c3c887952652220c439821d12aa24fc38187690bb21caa10ec0550776067c96a959d1421040e11f801f01a20414081821d12520ab405987a91421087603882590439081e1cc809100aa081c1f3421d8d424c92103c0910bf9056623493ba80b30744048807f00aa0eec12e825914362544118805913ee056452186851356066c4e18207003e08c406888190f2e0874081419b803e034402a83bb06fa0ffc40c879708d2040a0acc07f03a2286c048895100b227dc0cf801f0d1a185402a83bb02b20c3c3b58813033652d202cc8c108ce290c4d58059043b02cc50641d1812201fc00f81d105ee24a44b8801f03a20bdc10e846711560ab612789af116e502a10ec01f03a20be4048824f117a17f425889fa83a3024403f8023002a231c477809303a2197c47941d187321ef402a409388ce233c3d488f2812301541ef81d100fe01541dd801f0126238447788d90c2a1a343b693b52762206440985bd108a505c9f58463012223cc2ea85c311ca23b40d7841f0b6a2354285856f2969024e02a8093043a0ab41f28a42855b015415683e5143d0ab600f805507764ed440c879710be2114156421d80aa0f944fd4093843a0c3c04989b704b2097455b883c81271da40db80550776007c9da93b12776206440985d90b861e5c42287df10be27fc017801f282e141c04992b529cd0c3e02a83bb003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36cc37b8d8882cf059c19a824b1b12059c09f83070339059e183824b03f2059c6a5819d8dee06720b3c0d906ce059c0f794110ab2364c156823f801e515a0b3c0d906ce07bc3bd8307066e50442ac8e9d04e2059c979801b047e114475a427181b20d9c3bd85591d3a194429081ef0c2e1864303871b0e763bdc25488ad1042221c60686951b41095e06c83670c2e186461041f984ae07e46c6425784961bdc71c424b81b20d9c16e8cdb04ae0dec113861b0ebe1874187832705c209c419d824b0ef6399c1bb856d089a3962138c0d906ce0b7466d830f04ae0c9c17083410c361874138844d1ad215b46ad43278c3a0a7c14b8da3197215b49f98d98861f095c1c4838d06f6186c10c931d15fd0b866d1856d1821095e12b82dd86f61d7c37c425784ae03641b38cdb0c360b741a08da31822064c2b68acc85bb0dec3af822705ba55241ba86b70c8a03641b3875904420b8469a877b28762142170c61b0c3a0dec3af822705ba0ddc22683750d6e03641b3833b05c21b7c2ad85571ab611446aa42e181b20d9c66d861b0e72090472c8e670ab615b447a808685bb095c30d861d049609c4226937b05ba356c22c8cb285bb095c125827126f60d0460882b188b232e2138cd39068235ea12bc37b01b20d9c113875f04d60ddc12b824104e21ce415883410652351c35b86df0642155c00d8d55047e11446ad42b186f61d7c113826b06ee095c12080d906ce09c439c8d350656361435b832100361b7c2ab8d93055b08fc139c4511b3109c61388db3068a34d2138c341068635da12bc37b0ebe089c135837704961be2127c0d906ce156474e845107d23ad2125c37b01b20d9c8f6877b19ce36141938d8c848309041258d4b0676353a125c341068e38e2120cd891a6a0cf46c6423f8c3618742234235857e0f9a117c04502bd07e60fc8e73065e38d210ec45908a23332107c45908aa33620fcc3370692384a0e8c6190c36067421781b91ad1069e32783370da505ce714856d1c3d059e697833719f9056655085d5155903662de816701b205640b987590c364bfc117415982b20f940b9c16701b218640e840d982ce185c1208c5d02e6036430b823e82e7056430b8167048231746148235189e0ef40b98619190616f410c82210c3a07e4733932f049503660ac86170c32059c6418235189e069c1208c5d07d605cc614861d18e6186c63f876304560f94643876b043a0bbc5f980d90d1a093c2ce8371041d093e30b876304560bbc5f98e0105ea2ee210ec61707ca321c1de86191906069c38282ab074a200c107cb0b102652020acc5bd0eb20564107821c846b185c0b3824118ba05cc61486191906088411a821d16c60f6ca4d83c90f3e399c125c59d1cbd08d630b816704962fcc1208c5d02e6186464185bd0432088430e83d908f207e454a932f05f208d4700424b8eb20884adc82b9293608720b9c61702ce05cc62e82418432103c7d683e1043908fe11c8b0a82e71ab40b38617047e313c61485bd0eb2186c30c8173190e09043a092ff2c01090630b816718521ab411f8c4f02e6321c2de875907ca0564107c6dd0d0a1cf20b9c3bd07d6185c30c8c83034e1c1430e8c730c3631fc3b1860d161605cc11c94811032204c107937910064fd45f9423f8eb208841da83db07b2087211ac59d1bf108c65dd85c3176d08be9998b070b2631d210ec1670c2e18641038c87190617445b1420783922d942e18b6083a311c42c681cd961a170c58441c98b8a177464241b99dca0d346d1419d833a35dc69a83371a8d06766ba8e35066a36ca0acc1670c3205640b5c16b0bae55da0b5cb610b7e2d720b3c1b90c3a18640b3847b02d64e940ce8e7f1d8e12643508eb882d705ac68986a109423ae20dcc61d0c32059c23d8487092a124c24681b90d4205ac9d28e9683733a149d28d1882cf059c31f863b0f81059e0b3816b274a0674763848d1d2d067625284931cfd05ae0b58d29092a3b1a0b5c4ab0926344a0b3c6190c3a4cbc23e92cb02ce3a5c2558d0882cf12942538d2882b3185c30c815916da2d8c2e38b7282b3185c30c889b04e231e2058c6990c3a0fe436d40af8b22165458540a98bb22b52049c3f30d71024617c82fb17050206a208fc480fb1114224954f1a99016602c807d01020f8c4c6408180b2024402a807d07be24bc1e98991012626bc04087a7015e2662040c05900aa01f41e989910102096400f809105ee09b46db83df125e067c11880d107e21df40b888fc80fb016404989af0102007c04882f700aa0eec12c8995047a1dacb018819102602a44c8807d06a60e5c141407d80b2024c4d78081003e024417b80d107e2097400e8259002a263455b89a50c2602c40ac82e1296a1b841bc816b041e01f447e839d00e63d9a0acc081003e024417b801d04b6005412590d48163096412e898d156e2694309801f01a20fc412d9143228e0e743be816b0df902a620f8515135202a4497409380aa0f942fe409180b2233a040c95b00b35814040825d004e005402c809303fe02440b3815f02ca090498188ee81271ee4465807511f1016602c869101261a8c0ac960502ce020402a825d004e00541ef815f016239ba0acd6050102007c16c81590d4e02420acc68502b102c63dc80b083370b2c02a4093ac0a020402a825d00460054350955b019a) (ReplayFast.packedGroup 6 0x93ca9b47038c9a1944ae391408e03159485f800c8dff187486046ef813613720bcce6502f2098a376c2e1060e1592371c6b50961119e233820e8dc31d8411285808db74a9494246d78dae3e1c22d8f8c8daf117c23092188da7121481846c98b162bfa363c3570dbd198e3318a48804300640104117842e08a408b46c18e66083a35cc1130216081a176c2ed05de1ac603382908d5b2b1c594814717151a9e88590f306724132330c1e10275197e558858d1659195634982d9003e0fe4462820e8c872b4c2cb8bd286db0db4107463d8f7619122e1cc6318ca163457c40a9983630cc61880a9184905660ac85bf0b862a9230ec53f0a8214ec934461b8dde191230cc66d041d061e2b1928c804300840c346179f0a117c906411f842e08a408f45198a32055a306d20d241e121490845fda326463c242919486df4aa490e433d84d6227c139836f067a19120d4c2910352201c10345c583d2077c103459d868a41522c9c187040d11e623c92448a0f231411640df8a0e037a25fc71d097d1626383873c88e71c4c2394585868243aa2c1c79b29590dde2b88376823b085c114811c8ae31d7435140bb806e1e743c580ba8adf06d4103434586820d1489d456d87ce5482294c2f705f62f6228aca7305ea2a2a283c34d153d13fe8829163052a46aa20dc64f007a106a272d2e90ea512fe60e8ae7070a301a258c6e92a7d02f632d80bc894313440ce4487a20e46b414a9164890722ec351443591ee162c21a8bbe88f70a6c15090ce88f30d3484a432184e60c8200ec01b003a006447544738cda120a238d5f108090aa61c1826d055111ae3f78b470ca6177461144698e2616e21d7c3af0585119e38981f888cb0fd42d0820e85072c045798ad105062b6a226c58f0b2e2ff46218bcb050631a2223c1f90ac510f61a3834920f110ee107873d07ea0f9a217c42f06820ca4841442fa1160cd48f9441da5ea4f3a20bc5510855104e7f891c1091646fa1f8d3192b76475c24291c687d713e40b443dd87ba23c482742a98552496498543e99192314a1f1c4452c321e621e8c3a725cd0efe2ba85a70b52083c1b39252876f1944a5f43b580d6019c1034391827a1b041c843a586724fb21cec1d7040d0dc6119838b08e506ce0d983b7076a4aa4a9c93e681b30fcc73a82b104e61b5a049c0d901250d9e06c88fa86bf036446d42af81b20aba045c0d901150d5e06c863c86ab03643d740e781b2039a19ec0d90cc10cee06c8e0485030364140433381b21b8a197c0d90f0d0cae06c8e5a864f03643f2430f81b255b2183c0d90d710b8606c961a85bb03649cd42b181b21faa06ec0d901b90ab606c92ea84e70364a0a427181b251f209bc0d9026d095e06c887a849f0364990424b81b21c22120c0d9267908b606c880e84570364959422781b24b0a110c0d9260d087606c92ac84330364953420f81b21d9a103c0d9045907e606c86b9223906e60dc81f9178a16345e041f98b2657820dccacb159a1614568419d918a1be20b9c0d911f611220b3d48b040d036606c845b02cd03660b3845102e618749f98ea701b2059c30e817327e60674686803b0c2e13f407786a11d6212a445681bf104e3a843c6879f1a910676358817281b3059c21280d906ce07e429281b882cf059ca66817282cf05cc0b3861b0c3a0d5c73c819d03a3162c2cb8ae68373336c754417383a205cc66683e90372083c6684173884a11440b941f981b20d9c21e81f91d3a35dc292843b1dc907e621e80d906ce14f42938d5508763a2a0dcc22b0c2e086430e81b883a308ac30b82190c3a1164230817307d23a9c0dcd3a50fe106760b386170c36187461684351869059e0dc816707d236620b3c16703720fa40ce8d5b069a3ad20b3c1670372088406c8367282215640b941b98372059c06c8367043a11642158559033a33b41a68cb28373059c158417387d2334422f8e7882cf05cc0dc81f9033a059c0e88d770a4e53342b2822682cf08840b380d906ce186c30e81ef008a504461e85591c3211441ab8e1e82e707e4110816701b20d9c30d861d048207bc0228c3d047e111c0b942418372067430e81d10ada4fcc6ad41b983f2067430e813f03724fcca668565048215b475a834d1b3109060ce81f9037214a4113c61b0c2e325c2cb8b16833b1bdc0ce4221833a1bdc0b380d906ce08846d98e351ce60d1c6bb8131044e1e24676845f271e3a72113c2211b6639cc1a3824f1aed088611081671c2636341a68d4f026203641b3861d044e01149f98e5902ca15642288e54844f08846c6834d1a9e03641b38227271e3952113c22108be331a110c3490442364c30e822727e609ca113c3491972088422f8d9284430d241a5842d1a6907e606c836709fe336c21d81d0833b092c0ce8e4f03f238e41a48d8883f308840fc82d1049636240b38e0f033a393c1a692ef1a95088612580d906ce06747278d89069a352c0f7825683f3092c0ce8e4f1b120d346a581671c1e0e9c3af822728c20ddc3cf8e4702621d8c6f582c5058e340472680091986011403188a9279d067612580d906ce18740ce85571c7e07e49f984511c8507e622f8cc2833b092c0b38e0f033a1adc06c83670dbe1ce4120419d8496059c70786b704ba03641b3875904421dec428855b076e1b7c15f801682cf092c0b38333065e)) (q (ReplayFast.packedGroup 6 0x9ecaa98413a6f6009c1f593f306220cbeb05876c862311ec22787a684f7403437291008047009c897802326f61a84a66827b15360aa408e869b0d06009c897885d0f8223143c442a988f60aa463083831882139c61f427b8d420474341827b258221146c5822685530c44150841284f750c456f4023a99a1a8434d8683004e44bc011827b11421ecc4b8892912ca25844ad84ed226109ee95f811d2aa61a0c013824326d64fe40b98b3504f625943b6832f0f81008ea6686a10d361a0c9bd8071004e44bc23d889b0f66008c00f841f09022a6c13d8c61253e26e417a82a891374dec35094cd1136009c450d12f07cd226e01387a708f64afc08e824327f205cc227c44f09fd1e9e3d391a890bb256c4ae837d12c11b4e7c384a91f1d08ce2f085e5193905863698161114208cc2f2942c81c313e4070475f8ed64c4a369c2f517fd058659d82f51661009e3af802681b72f1417a8bf8804f009c36940b9803a1ae2013c0b902c20fac06d93a52952009c16293b3051a217400f8921138625c4aae807904da3d642288f5690bb036c16293b3051a02e40b083eb274a009c44d869f10b9226e06380c929521a8c08581131136553410e489ba74a1bdc44182410e26181c2b4889b217e2f1464e8b6d18f217942eb40b982c20fac06d93a50dee1bd406380c1019252a4013937b27e604440878109257a020c62986a300c21d94ab7820701721b4a43dcb010b1e31a205cc21d0b52182c24380b9190e30a463c93ab16c502e605c8b23115606e42f2829522ea116c8be48618b1e31fa3f8c7130d8505863f880db8da6058443081172bca09041cb92fb01b521860b0937b28624e541cb82d107a655f443d47bb815e31e20b0d4a9004e1a0c37a86f70d421a6c08d811d2aa60384b1593f3257a083c3dd864510c21c4c18386070abe058485f8b19115b163c64b48ab957216545b64883814e4e9404744218842302a054c0a90406306a130c26116f51aee60b8c230d76307a393c8170e4d21f602a87070dee4e12013c0270ebf388c1cb47018e023c2c2478f108e0312a42488fb68c3f028416141bba36e48ec7cc916f0376465a2ebc7111eea454c14c90ec8493187ca4285d68477158409b8d6a83fb1d7c2b4415f8ca62d5a013c23b09f207f400a8027257a557441a886102be1bdc12e81790b2e23f20fec87d072e07f4b0992fa83fb08ec43e886111061a7c1cb83f304821c4c3dc86f7269a0fcc34f824901b6042c9d280c7043a15a444d85970e01036e16881fd01b60eaa44dc1370675175e31985d50bae2d92441c6a1047521f6369823b022250c434f86a126f64e541cb887b87e63704120423b81c208ec95e955d023621ce9d284ba8477038411d962b10bb0e5c986956b09751fc616586d3a69a0e5a11dd5f3286203849f9823b0d1e217440b869b26f61bdca6688610c3e55bc1cb934d07a608bc18e88bb0e1215a40cdc61f0cca04640dc83f10172066c271829522f908ee07093f30dee5334a1895f310c2187c35186750d061f0456f885d072e0fcc9a68093048208bc1dd82cb0aca1c0437d87130c1608ec0b386651d9a4d3c3f893630da521867d6839690bb0fa4b0580c72aa52146a9f960b044a0c1a332c58b0b2e2c1a0cdc597157504662c585971621038654d92c107d6038433282170dea089c422811b03360462422d431257a1c4c2404843822a043410348418e0e090206fc13f01bd20f614590e11e760a7486447b1891e346a366c69305190a2e14586cd05460a847a947af9bd20a546c347a7a2060a548b044878f4e1ec2051c0a308f911ee243847b0f5d03161da828e817f02fc062802a8e231c447ae82951e9103866ef92c11a860382415d52b25ad208641082a5053e432a410cf3d052e3d52239c47305611e5641084610f2920867cb845924710466389866d119a120498b86bd00320464553844a902b227c40a829f052e32d240dc6b7102d205644f8cbf0532361a0b0c0452be6058233bc67704d1203eaf985928ffb5104a9a844a888f0fdc040844689a313442154661a65a1982040c081156d1fc692e9363203d1fae18c83968fcb17042ed8b2e8f7b17643de4007800e023a010c021040d1ee6a54860686230c443dc8fde8fb72b445d783851741172e5d68385173d16a62b4856503c216a43034593849e164a0b5c16b190631e42e58b6282d72dac0b547d7979e173c59847bd8bca2cc20bdcb8b170e2e345ca8b7902f62e4a3ddc32f0c8912ce30384b30c011ee61888fe28f67231423247b1a39611448e047afa1d6454414b91ac8f5b43347b647a788b611548de47a380aa005c39f479f8066528a3cdc5bf16e91e6610c81370ac919ce33988c48f2b11547ca4791918a19143c4c2e10df11e1e22a845b22291e16892911888ff11fc90e461b87ee191430d82732aad1dee14687672b8912fe22684bf05060e2436447759722162c5ca476dabb22ee23b3c44d0506162c3648acd07062bc23b1cab10b2e2cc20bac175156d1d7e3eb8564890b41b41a691ba8827104c24e84851fe9167632595d4868b064c0ca8f1a84c716741a28343217507fe131845f03fd1d6613986448e9b088c33f82f08e832b442c58acc8e7701d452a472da8de058a395c1ff08be4e9413147278ce61912392c17917291c46151829d21a11c269de86068e0b) (ReplayFast.packedGroup 6 0x31c06080c9051a0fac013912f01de1a7c089817b032e066c0d894a118a606e20d8c28d0f09066e1658449047e220a0ccc1610046007c1468685004e44bcaad95e5022e05ec3c2824a82c3008c00f828d0d0a0fac013912f03320444077816110b90666011801f0d0a0faca66828d004e44bcaad80ef0d3e05ec34282d705a24aa40cb910902761d9c39c814c832f08d425f86e90495007e011801f023f0fe4a9986930eea141a00fc28d004e008c08f801f107a06340cb869f01dd065e013912f00461a141f5818d023e031c064943509be044c085817b032e528412580871105065e0c6817b0c761c1c9d286850ec21bcc9c582cb03964e142de831f07760b1410e83010e4a4cbc56a86290b4a1abc5d6417b8a0e005c69b401fa74a1a141f5811127e603bc12d801f0331057e1ed82c2823f047caf2811700461a14aad83eb004e1c1c115822d0a0e072c374877501ce1114146815f085610b441e86290869057e08f811700465794342955b0a0e1dd4146822d0dd2009c89782a9004e008c342827b05a1047e011868507d64fcca66955b004e1c1c077869f023e1134107411f804e008c342955b01de043408a83eb2be650c4342955b0e0e53343b086e90de64e2c2c981cb270a07840da85ad220213fa077c685017350d42b8868f002e1be200fc63f003e4c540bd40838272081a011c0230192020c1fc93b30d264e543ba82c90d460a44a2f80b90ca9020e188802303aa044c34f84df0336020c08f83eb274a0324013912f01de1f6c13f8055037606c4379846502be074c11591090e26181c0cb41b180aa4e9437c81f706021ba437388c50eda0afc0af819703620c9419f8b8483772acc9d280a725524cbc447827d02be190c0dd822b03a735f401a41bb8ed24aa414686f91a6e1ba4165876d0f7a18840dd887116924ca409f81d30cbd09fe1888083004e44bc42e80ef004e44bc01180c9023e0fac041819b03aa137c34f8113062209fc16283010de60cba180c6f903ee19ca13fd3a5014e118c4478643060209fc11543018fb61da455986f91a6e1ba4165877b0eda3d043de862110de21c441f883b095e06243e187e906020c14a0b8b9d070a2b22188c0230192047c1f581d50d3e044c0cd8027051a0a2c9d283611e820b2e222844902e61ba400e821e83ab066c08f83eb00464e9401385710d461a3c37c84bb2aba570c35a8ba28337047c01181110d461a3c2b8808307d64e9406380c1004e4af49f9828d090e0fa4af9956482c311ec630838f1629020e041811f051a008c9d280c9004e44bc41e8161059e066c34f84f9057e057c30b419b80aa15c43519437102e5514260416180460324013912f0776058426f819b17722eac2cb8abb15a9066e26f80a70ec6066c5e98ad1175e1ef43b581d51729066e2cb85db15aa2b120b0c023058a047c1f5828d274a030401386a32ade38bc0bd8d6e8107008c060811f07d60444351956f0d1e15c49f98109021e0a349d280c70192009c89786f902c2015432284a107d21ad4abf86af0106183410185c282c3008c060811f07d60444351956f27e60a349d28027058a058400f817b03330c444b2417b8bfa0fc416d916522ce126c8b0416180460b141dd8027023e04442b886f901820fac351956f0d1e054c9f98109021e0a349d280c70192029c897864509420fa435b86b507ce55fcaf986af077255940cc84130c160fc40dc819b02c2170a08fc28d00460324013912f0d061a6c16586a100aa191446287b30652047c1708273044e0cfc38994f70c0e2a6c0bd883d0bae11ac41043298d06008c1658055274a031c05380270b961a8434d8791094208d42b38e611e8e0ca22e5c0230d061a6c16580c9004e44bc27cc0550f661e4471b86e502bd008e011811b004e44bc27c86a12ab6579408b87910eea0a342e5866f041e1e1637487668b97008c08d86a105a113e6011811b0d420b5c013802302361a84aad95e5022e1e443ba828d0c7613e49fd912f0b9610ac41a842d107a0b441aa800f00260afc37c8449064a0f9c374824303ea17d421ac17b086a39922e5c0270046046c350955b2bca045c3c88775051a20f4168866f04f6172a3bac2bd2765172e10786e90ed9113601a84511c8104762e58aca8047008c08e82d68107020c030960b05531134154411d8d42047434d8683004601540138790890f191437c960b0d6e121c3ba83298f0e1e1419491fd08a248023c3c78708b6115419491fa890f11ec24382a10f0d113e57d838315d90aa6583858b050508d644f829705363602011c80f004e44bc9bd823500460fac9f9844f299a556c16892a905521a7c44d832f88ca0f9a154d55305520cba407c027225e4dec9ca823500460fac9f9844f299a556c12183d905a2203c34f889b0df2214436f8355044a582c422485185c2214444f80350eda0a5c2288d949137009c897937b272a1ba4422c4bf0ed9203eaa98c490d451ebe3d784a5094e34923d7cee70952347a3d3ce07095233e23c4c38f07062bba11ac023299a0fac16892a90276556c013912f0f12182c11a84a08f1353341f582d12552487408681150d3e04ec9bd939507b219840f787891b9e19bc6dc820e8f131d84374880e889f5334013802305a209ec22784f909ff4fcc9bd8e2f0f4e114427f46e58f5e227a227c02705a2))) (q (q (ReplayFast.packedGroup 6 0x117c8d4448b9f1a06448454281813e028c23e801905010fc62ad83f104550d161a28abe890f0ca45c24345868a4d820fcc48d23ad07562b281d501da07e2242c66f0e31120612d835488f3007427e41098eaa1b9c084446b918a0d5437c42979ca20a5c15287151df90d561aa841288d3136c233c0e9051d0a2e8758f73054a46b212fc25f107a0a2c79940eb8d3203aa179c6e9089503ae07582f2889f15942b485750a2511363a085970b1e2f2a1dacac10b2e2e820dac019036a0ed2223d557051910d6335866f045510767e2841c8847517c2c043878daa18c4367436b90020e4a194c32906d50c6618c838715c20e0c56e4387871e0e1c601441f851e006c333441da426517cb0544138de608b417086de87e31acc39786de87d74aec909945f0af90fa622f84511f110f7603a8a6687031bcc2ca858f0b2e0e045e28bcb17421b6428781f3259e1a5c2328748871b0e3438e8ae6871b163c1c38c0686ff0e341bf8af10b162bca1eac8bf09a9043621c85d50f350386070810c879b0d24ad0431588f2443a13cc8b104f20c521dcc54922750c5618a92670946407a0a5c14f02962ad21c4c389182e2d0c1e68c2a874f51e49eb433186620f721c4c38918be0f3c5aa4389879217da1c2c05503d649c21a3c34705650b9e0f381dd040d04d61739048810704d4041437d8e26083a1bcc21902c90dde2ca858715990cbe1978ad086d72b041be8ac4867f165c197cab1157e2b0c3d48ad286530e345cc432594fa29342c68a7a85530b4415482d6860b0c141924327a0e218ec42d432595c60e3c60b43238602120218dc3f3080e0f4c2b7418b86363fc40c591c486370c6c25284a71ff50c6e8f384a91ff1092612483d486330e341c4837f15d50c4629b853f20e90c161c6838915f50c06334861885cf0d2c87842cb8b0a41ca164c2b105210aa615c83e685071214871427f832e0c8a06fc389071a2be202dc0df00b509f613f828304fa3fea141c4a309123fd213fcff723a6125c8ef427d8916475a13dc60b290e181a131c6e10c790926124941d1ff5092624784971fe1090e15e8644847719944308b0a835b06b430f4235a0e643ac8f091a30a821d1a119c0a509a6542a113cd65074907f60fe8240823b04743c48c3b070e2be2101c5910b2a0a0a00fc01f22110786a3888a883ab15a42b285ed0a3d07263258694838b176c0e441bb8d1e2b920d8c6810337007402c8644831b14d42d14181807a07120b5cbab158e0e2c5c54161849208cc5b64115967e2dfa070c53701c1043630e8b4e8213007402c872681c314f437f40dd8ca6108c3f740a9951202a206dc5650ad217d428f40c7803a0212054c0a91759030613194488153299417c8b80803b52a400e40258e26182200fd2f7089d0076012868507d6007c37583f7003a02a406e80c9018e03049d280db0dee21f4070821304462d441b58807043a1a7c0c682b10d82175c38585690fed03860ba84450dd60fdc12586fd0a0e1a7c25d40dd804a1a1400f86eb07ee5794aad822c8153007c37583f7004a092c342801d284254dc95e94310a0e005c1688693039655f2012c01f004a1a84054818116a254dcaa940a9804a1a84b15801f0dd600740a8837901c2506425d801f07ee009434d86fd0f820c1c3758227003a0544070888f06f25064b0587130dee0dec37d86a12c5619d43e594212a6e2f549e786ed217e4ecc9e8860b058e2acc59185c3040633240b5875e804b007c37587cb003a0fdc084869f004a084c1118185030205f405480c9018e030443a88a901b6015437b821d07ce107c3dc84470a0102a600f80250446084c10d81090d3e0ac41fb955b281a50c416882d7075619bc1938790804b007c084869f0562137c1f586eb0f9600741fb81510dfa0de41bd86f70e265064b0580250192031c085811102264e943dc8467043a08ec85f81ff015100961f5801f0dd600741bc941902a2582c084869f0dfa119437b87cb07ee04349fd8c05004a0374147410d86f20fdca668bd5021a210c602811505ae119c2d48661217e046e63c85971609042600f83f70212086c1098b510e0a554a084c01f0dd6007497a86a302a61f2c1bc8109083a0844121811b098255c41674139894a4772084c01d003e15c49c640db86ea5524403401d81b6042400f83f70dd6032408580c104ba031c4038113040e04e443a869f003a083a084c0db003e1bac0b0825d07ee042208cc2d1032e0b0a084c69f041e09cc32280ef8cde0b4206dc25d003e0584351881706361adc18c868f2a724bd40a983eb0f96066c06493a5262a545497982cf07ce1cf406d94370b7603bc30140db82c2054c351825d102e1adc97a868f003e0c6418d819b01921f2ca8a82cf07ce1cf42de83bb25e60fac98a8875274a54e4375810928aa0decab490bf0232170c56a80db07e231e206dcad501b50466630811918da139c63c411987e2036c27181188337046c6e782d083333e3415191068213030412e80c7100e0fdc088810906ed065e16883a705ad05ee95482d082c3007c1fb8683021f097434d875882130974087810900c6081c09c8874823f16ec2a5846881df0f6c97382e6804f116490a4023860e15fa00fc023023e008c00f828d0d0a0fac013912f02c206649d280ef2aba21741458f4081df008c3428199003e) (ReplayFast.packedGroup 6 0x13fe30786130c2a324a145c28b033313fc0cc458d85ee2f6a2c5cfbf207a03d48f040ff846e03fa1a7c34f172907163de858b1665059e0e2816716c62ddc2e68b72813b0bd452540218586187c04e80208b17176c5e945298a52348a276ca5b14ea0bd453542f985f2305a07cc6070e121fc207bc4ed01f203da17cc2f917b516168f1853123d1144e5c38b9707822e22104d4f3041107160e28512879b007402c41a984b206a2090c33902410cf60ee86608527097419e41b38e2e06ca086c293021a0f32221c66314c903ee0ae815b005503e607d80f91e1d06560c981951e510e361c684431861160629895ce8aff17045904161887e0582041c0830639144eaba851289f30d3479b44d9a42626f414640f79eea03dc7fc4487a8321364243415982b213e22becafb0b2e31722b7c6bd0af514d61fa831c837706ec305420980b254a4104451f80ca564203dc51f08be01ea28fcf6d08b246f2286c55f0a1a147a296d3312c0d145e878915705323de2101c1e30405144e64385cf1945143e14e82951e891436ac485688a0f2df4a85450184360dca27ec3cf1ed513e627c8aa289a7134c83a44f9955e172455542eb85d6510206dc79901b513b68ee903901ea3eea272d33105e1134e79680f51fad12c68e191c90a5a4712257d371014a26f2097c0c3019600aa096d2f32b3604b409786b8890f035c95d94f885d74dc4a0c956b05d5108622f891284c310843f7865304c1108632984210fdd12161368a7281cb039445a447d9f7e0a648bf41e58fca1f5a0edc1e503b6081a235c01129a5113e88c917305323e8a21fc43f0bc617845dd443f9666177c59443d5887e0f52221cc2f0b8230921decc4718ce0ef4628438d871a309c2df8c2887ab110c934852525050f365bb85c916e505860b08632876b1c3407343ad8eaa1d7431e438d8ba6171c61b40eb81d6484c4de4315862a0f3489d834b20a90df6213811486e71c4c2dd428594c20a042798bb883ab132c0b941cfa38a3dd422991cc82fb0d9c103817301ca00aa013c1d5004e104434d801d00b2073c34188c502f9073e01386a10dad03a6222844b003203a414290da82fb0c641fb8373039e05f41604377803a04521a7cbaf07962f4a19fd0db07aa03a42254329875a1212160c01d00b2119419542bf86024c5a14dc0950ddd0a5e0f693e0850313bc2768a668407056c0eb836700550756013801d00b21a6c34187c1118a128437c84130c5a205422641d390f6165c36441bb8aca15dc227411f861e0332013c11f004d03761b98318804f007402c802704d6227c1da869f069e104c00e80590406009c135889f076a1a7c1a782e10c8a0d7c48a86f308ca0374313841f042a0cfa08ec5011491009e0e981bb0406104401381d50df21bac08e801f084e0a6c1bb41d58376009c101801d00b207541fb83730d6e205c20941d588220c620e9c2030822009ca3b83188377080c20880270376189c10981cf063106ee10180270822007402c84a111ae139431d85ed01ba34dc34786a30c4606ec0ea86f90dd611149818281003e3ec408482c127c20a5c24340dd840617e400e805909421a3c98184110de6119406e83e703a60ca2013c027023f080c21593a5106a0b5c1688411009a004c00e80592606128431d81bb057e19c4337837d071a189c1088217023e10d4404438d8bf20f9a1bec6e90962154437c40278406007402c841106fa09ac1da889f0d3e0d3c379835f05c211941168027067e085431382d129fe0b3a1bec01d00b21b5c34f802707f24be446b846a804f080c208801d071a11f410186d709ea0df4222802686fb13d434f801d00b21ba425886f90d6a19141be84d3095e1c4c313821704550df6374960b29c608941be44af8892134c00780190b4a17c4066910088fb080c98186d709ea104400e838d004e111422486e911ce0064a79847d22010e3608a84ae8047191446480228703192ca78826886ff3e441a68f1e86ab0c1c28b41e18d26078219fc01d00b2090c9c1432986aa1b74aca4203867e080a18fcb95172e2c944068b86853f2e2c5d28b2917761ea45dc420384060c7c34f829f03ee1be415886e9089a0dfc1c6429f84060c7c34f84df003a0164379846504be113470d9477065205dc99b8381065d0a6e14f829b054e3d5a14fcf6d053e453218fc5710df20c7c1f4c25f0899080e101833f876a1a7c19f834e876b007402c92f50ae21a8c146955710361be21a7c01d00b207dc37c82b1118a13e4146433f8d3e09ac44f801d00b21bcc1af82e108ca2454322841f26e213f2101c01d00b2097c22686e90df2080c18f869f274a18b41688645090219c467f8e451c9637a46c38009197d0c7e00e80590d4605a437188168407097c22686e90df21b14a3b8e1b003a016436b84df0d3e18b42328645063e235c1da84af067e080c054850f069d009e1f480271f0d0d3e00e80590a0e117c1a78f8e8a0f00d488191ef06aa0cd416882cf25da42221a7c45f197e3cec1808041037e3e2a19fc01d00b20fcc0bb840b266e083c19f83bb0e262b445e78b311752051c1a74501958a0be455e44ff85420a9c7a244f9857a2452211cfc50845139e286856489cb07cc18c44e38c96139413244d584462a9a269c4452c1212c218cc319090d12fe39087f8836b006c0da44af9ed2)) (q (ReplayFast.packedGroup 6 0x1efc3e387c30fa61e2c443863307663b9c3fa8ddb2a1621fc75e43b387ea0fcc16387371bb60f9c0db83b28c67022c3d743f7806a001c1b484a70c6618e437b83f707e60c646c346338a6e00d2003c0070c630624047462d89524b5a1cdc6552af10c5e03b807914a1036e39080da85bf007452e40db87360b7a04fc1e901361694a758137013e18ec06d42df85be0c5a1acc12906b1188629f803482c7058c08a40b5805e02d228ec51d20aa00c47a24037806e533478d403780e24e947e5803720924164152906b0dee114c21588350a42003c29787b520d1187e4409222864f152c218801100260c9a2ffc64b10a61f2413445fd95fa03322e5c64b0b95175662587f28b970fc444a400180021e7a189c3130a11170e2a5928c87e31f14440834d0f9d0c160c48304815b02b41f842178eba085a1cec1e303120e7219fc8bf067d107e20f828c86370f7c18d42038092080a12dc1891105036612d80d8825b0624096424384b6090a2e0c70b2b2d15fe04586a28af71a4423c411f809207ac08f4553809a154c9d0456d803a3c5a2b3d45908f10dc611c83c90f4a0dc22a2c10527e215ca298c08b02d11476019803d1e51057e16b815f05a104dea7585a50c76027c28e8f43026d1176088852c88a7031c79890790a623f6407a802f0116430c2a290a70ace419c82b800908ba114c85990bb29da42aa2b3c4a90c9220aa2a2c0c71e62151422c90aa8a8b41e404590c30a623f640638f3120ae0024859890d08c242ea298c531274a429a298c0c708be3cc2296d59129ea017c03085c480d709ac44f94f300ce01ac2e2451194f213a42798c2c86eb088c1ba86b089db1c7c0e441f9894a07e20e6c1cd0bb215fa268c0c3195d0eb670485311bf90da606383608313022c06383610311063e0638026831300741b480a7274a00d40c785bb03121efc3e187d3110e134427685bd075913b600e889f09da543c7738e07052e02646748de089db227c7618ebd1bea0a5c04480991bae0b6c93c44d18c8254340f582ce875b029c0c7803503121f0c44387c511020da42dd8567003a0eb47798e312a3a069c2ea8723091a39b476181eb0c810eb6a8784a50ea64b5c764950d1bc50df61fb83f306310da637b80c7113e09ac2ae8026864b0074276432180763052130c03f02ae4d4c214423184622f4c2e68bb8846317041184235892e4b7c046888c831b06440c64225844a54bc5924225828e558a10bc3690641043e1ca883881270eb42bd408b81161a8400e85c31c2a024a045c6830d42043c312842b0bf24f2c315801d299a024c045869b00b2128412085a107ce09843ca410f803a5334049808b0d360164341810f075a15ec1838644821f1a0c342883500220074a668093085610b404586a10d360164226864509a2128408783070482158c3898a070c0e15147d68f1703a608d473781ff85f60c92045c6a1042e4abc04581ff299a0d8422641ff803a1a8410b92af04521a6c01a81ff09b63c5c2288ea283ff022ca7480928117007435082250d36016437087c12a9e022c01a85cb08b637ea049c6a10d36007402c87c10126022e41a842b001e1124225954f0446089404590da81271a6c00e80590f8203a4a208093004d03a61fc86170a5a0c1c1f540938dee1a84ae6801d00b21a6c34187b30d0a1f04a20809303fe0df4273844b01d2006479c93e10ad9139e682839686fb51041be80a9052a165408e41ff89ce17f2049c6f72b9a1b9c00e805907e63eb43158093048209cc07c87130abe059c043871103fe3982273c56509ce144407445fd86fa02a401a8307217d099e327803306860a94133443d8222147a173c64b0f620352141c0c71f060a0c22c92028507031c7c1828308c2481a141c28323fe469c1739003018e3e0c87f890d240a0024350920a85cf0a0c9d291fe8507117c0638f8283cf169405241d583ce07541734135850610f409a45c3810a12ea1f2c3e50856170a1f2c5ff07ca0154342861e8b871a141f2887d0bfa0f9402a85c30d1e005a2fec01d07ca015438380850e7e009c37985fc8c3f1c1c3a1458580ea2982295d5ed085112c6258852b0b09187601c94ef2739186601c80331dfd185ea2c948c8c1b143c0b48f168c0713d40b4450f8a1e4c922fec26b113e096411644d99f62136422c845f2496125c80c45f7a60611e228cc6ab024e14620f9c39503e517c61ec93d2860b07b4096416b860a05aa15bc65d056d178e6d48e691a1d175601a8639031d174e57d858f18b10ce62f6850b11ce189c3aa94fc862f0ce418b45cb87f20fcc1be45c980ca519a1bec37d0151171e9f08297274d0db6a2c869906d90ed62e183b50e7d122624491d481b715a42e287fb01b50ca61398329041d00de01780371e35170e3ab873e8a1f143caaf45bf8dbe1cbc1154593aba6446226cc7010b250ebe05284d88143028410f866f075d16ee381933886b30d6495c45ad8a5a12ba2d4c44b0975168e2528638885f10bc40e40a38b5a028a0fec6f703f914a644b879d1a050ab61b482ac89db14a427644859502121453344998932471a14ac7ad219a3cfc14a8f568b273ea47d084971e0d13e678d84f91ef116467f2903d069a3f4a29ad369114a2a32190c535064115be83a91a5067247a2295c5430a56479217cc2f914ed098e464856f04c5) (q (ReplayFast.packedGroup 6 0x5dc054428387c221f2080c1011702037c5ee4101850604045f593c915b2007453880751c2216f41268bf115b200745388fad081e2ce41dd86d117b9040600e8a7115b208dc1e583ff10321e5c141807508724c140808bf717e202cc59c8247297510e600e8a7109de2fc2141c28315b10f2e5ee83c907962ce41f28bfa886f1b9c37c443589ea14c220ac5bd27590cd609d80e8829305245ae42838b2e2fe2137c3351949067e13790bd08a50556353815508a60cd41414155866e055209bc19f0745001e00381368827001c22e409f800e027a08fc007023d1006003891c86f3001c1bc43f9800e14b20eac00703a9024e0038092876b001c1da436d800e0db2194c00706510fde00385be8107001c04141fd800e07f2010c0070041080e003820283b7001c0ed42c1800e0b02011c00700450d560038354857f001c15f43f5800e17120bec00702f9031600380c487e7001c20941b5800e06d21dfc00709010ece00384348647001c1914301800e0c021d6c00710810e8600386c68737001c1df41a9800e06a20b9c00702e50d9e003836685bb001c16e435f800e0d7a157c007055d0d5e003835681cf001c073433b800e0cea199c00706650cae003832a861f001c1874307800e0c1a170c00705c109de003827684e7001c1394257800e095a127c007049d092e003824a8483001c120422d800e08b2115c00704550876003821c8433001c10c420f800e083a103c007040d0e0e1c1859511590e0e58e858716310dde00e816906ee564c5434377a5ea007406383770706143c52f4383a5ea05a43518377018e1a3c0a98383106a0044025804d0a1e2b141cd8075164e563c5c44383831e0df4273844486fb031c25d4377818e5104147800f106a12ea086c10d26ce10e464d85dd19310da61a1845286c308dc9fb432195f601cc5d54287895e11e2129d59b05ad03a6129869306c20a1ca3880e908922b1c7e2858f17690a1e003828706420d845d5876b003a298411e82530d2613ec17682ab09020af415c88c50caa2e9438983c1176e4f5c401881308020dec37c4361850e007419082530d2613ec1b08a850ed60da41768a7f05560af415c83830caa2a0c38983c115264f5c4018813080208e45284369803a0d84129869328e203a42248fc514a2163c548436186420bec1b082530d2651c407484491f8a174a074c4fb0d260ac43899371095e03a4121436186420bec129869305da0ae462284fb057a195432286bf00ee031c00f8c39182e0e5c1848f7a850f0c8400e828718be2a5c17d8bba81b31a4c93a80d909790c8600e82530d2613ec17c862f26e2516415e80d92426195438984ae85f3022c97a428784a613ec34987070caa0ac415e82ec84c316b423c425386ee094c0bbc3e110fa05da129c253003a2a5c5fa82f71775094e1298597050d094e190826104a60a1e1438ac684c30ddc7d68b3705ee2ca2129c32106ee0be4208839506f609349a883d3077609840a3836117c22f94129959e86c308dc17b8b9b0f422e92190c37705f210441ca837b26a20f4c1dd8fad04c200745308a6d14a2295c53f8a83062e589c0a383a085f3007454a8bb905ee2fca143c01d15ae0bdc5284261803a29dc2c68b8a829306dc0a48b0502962b8a0a4c1470292309212dc59518ad094e2de862684531a4cabe4225894a1f620c4c18908b211447c94189a456117c7ca41638d2251ec234414f829e423c9d2814f211e3f3c0b194cd1e41058e827808b2136058c5d8906c82c7058c230909482c7053c84787c3110e022c84d904f0c961164848890d10fe424a0a7c14f08a242420a7c45f1c2a3c8208bd365098a17bc23c4115809a30f206ad3a505ad02d657e95a705ad02b61228396806b08940068ab1029e2afa003c08b015a00d444f826b07e608a40b183f904b6031c1b0811d000e0fd4168842d2a1602d46558cd3092e338a05ac035032234c46778d7100123572056c0c7000e4e9408b403586fa551a003c007006a023e04582d6806b029c3184007800e02b401a83f9011e029c06a83f3022900d6003808f014e022c01a83f507f256a42f140ad800e02b40478035014e12743d386a11bf502b60038d3f015a00d41fa83f329be540c6fe83ad1c1204a432692c51046220405a8261299e573a05ac34d1b0102b601a8de71b020cd431087d8800f001c056808b1c0d02b601a80071b0219441b4818919f200ec13287c3110e0fd41fc83f3095202b46e4950b1bea1874a678c0c815b194401d82650f86221c316400783120354aa180350eb60fd43b2876107f20fcc1b48007015a16f4319808b0b7610ec0db82d12a160be412985370c720c840468d9a815b0da40c4803507ea0fe405a808b05a20aaca8585e3015a349467995852a5902d60039543031200d412980ad0952127414380b5066e3b5c3508ef2816b369405a8daa850f550c71880b51c55094e67d8cf3066e34aa06ac0c7022d02b604580ac816b0fd41f987d4815b00d400383692a86062420a889f04a60fd41fc83f30b7602b40f783e705a21c6ca8580d51b5e360c6d58d9b0d56196c6068287011a4b9444584b5086e1e2c6ca80b527e632d206ac6390a425042056c75b07ea1d943b083f907e610ec6d281b70c3a0b44a858ebc800f062401a889f07ea1d941fc80ad000e0fdc6d280d50ca2) (ReplayFast.packedGroup 6 0x142c58e40298c2a184427b8b130bda2c3a005c1a71b2200a401d810129e600240d380db1aa6022c74a86150c220d3444a87bf0f8e20a43ce813d2b4e332c958800b08b239dc4578e7d0cb611d209ec09b013211b206dc0c92ba20402064c101034e03246a983050075032600481a705aa3a2428188491126022c74a86470f9e069c004809f869a3642014c1a70012022c74a8647020218440f681f11aa6394c2a087210696027c74480290a11027e0d38009020207c472981ed1aa6022c74a834b036e15040ab8dd101b6385c06580c3019201540ef81e90076027c09e8e7d005641440358367105e36f473b87730a59055e1a587210c2a18446c8803d25b2370c3df87c70f8a3a24414879d1102079c0ab92231cfa002c5274297912a3642117c45f08a2333c26180a302e5069e0d3803b045e117c66a8451199e130c45780a308f2188c1b3422f88be022c672848f01d232f20d3c03b0826040601781011a0d050622f8141195905ee028882d2929050e22f8cac828311440958d0a820300bc07ec45f014b031c656403b801202942a083c5005e0bfc052803b0012149cae882e2814b00ec01782ff001202441d880a505c6140c42987c9251a15641e288950615029601d802f05fe02442e183b08123117c063835c8077002404582fd06b610ec01d83b1094a39244338823076e0c2a01dc02f274a0bfa017c02f0012022c17e803b06b60c2c04882e30a7212f4435886710d21f244448897081a22cc08080fd061a0f441a8403b805e002404582fd061602941d8853d0076191c2548429104e1f24053845d05ca0244171889525c20f1419b854f052d029604882e3064e0b941858615073e20dc3e4878d092e02441718039112a539423583c4812302441d880a506b605042ac83c50b960c2a0a0c0a506b6149c28188530f920c2c44a840d078a504407e40a58956179a048c03b0b1900be004802f012200ec2548fc70b0e05040488009005e12a4052814302f6191c1e5845f018e33520bdc6110b4a120463b84c30a9e11446ac41438076191c25484291046219c25e88270f92207c3e98da725c2103419b8e6b1c5a4b9c1e88399297a3772052c009005e0504048803b0c8e12a4214882310ce12f441387c9112a369c004802f0282024432384a9079602940748df6814b184430785a5090213d4641409182f608bc0a0802f0012050c47180911a6635b438f84bd10d6219c43487c91112225c20688b3034e053c69e83d11a890246004802f0282154c117817b0286238c04880a5121a3aaca66845919bd02960a0802f01160024309860f0e3e12ac25e886b10ce1f244448895116635fc05285bf0b8216b2048cd9d1d7e357c25e8091112905ee1178553028200bc004817b1d76140c429884d0f92219425e8ebf271e357c44a8d9c82f708bc309860f121a17bc215817b09ae31fc2f1842d0ac5178e309860f0bea178a0bdc08b014e13d40bd45ef8c2a1844309860f0bde327c27a8c908bdf243426b45e396e202cc00e8aa88bbb18543098c7518da171626184d68b7f31ec2858c808b5b16b463c44ff8c2a183c27f850b191908be0048d91005e05042a98e7d08d208bc74484ab1d1e029c0f385bb81160b42117c4ab1d1e00e430885030626214c42585ff1aa61f2442a83370692524c70b8e53026207bc309860f0b3201e41178cca8aa700242a9802e8b5b1844309860f18fe142c64145538c2a0e7c4148885092e196c323867888d706dc2a941418012148421d81410a7a58b4afd8e8e8283148401780090b5a14f42dd938f0b7e39f40a0863b08d641c22dfc6151b220e7c41b87c90c8e40d22ddc5210a7a588a2d6cdbf0a7a0b522c6c4a91f8d161e0748dfe8a67184c3078c7e8a5b1854309949c88df125c2548e7c887714e40044359811a185430884951efa10ea017c08b06b2022c2968e9508de00bc22c8eae88df022c00485410a7235cc9c78ee8805f022c2968e95121a3b14017835999ca022c29694cd1d2900be046808b0a5a3a5400486150c2200bc23788330eee219c2818edf11c614cc6b9402f811600bc0048611092a10ac2168ee91b5a35cc2a58191069a0d6476f45338876050c774452d81160024326853d07963b1427dc4511d5e04ac22f8ce4897b12ac72444818c2a18443098c6f18e2142c636446d9ba2414473e446981d237ca22ec2ff0762193429e83ca8877184430784951efd10e60748d40879712447dc882d0fb90ef62288eaa868f114468542d58a4e3a2214bca5906a1096e32783f081231f24435406381222ebc17b8bec80870064224400980123bd435082d4801336c40048e9b08be010a028c48f1f85002600493a51a590026021800908b23aca004c04305aa243476580091c15010e67580431a5a533474d84a900c5010e02193a51d35010e02182d50222016421280511d96026c1048063094a3bbc3448297013e39c42298ee3068e14cc3df88490a09018e0748e0a80a3010c16a81110c2a1844309865b091e11b441787732bfa54dc759805100c6110432b8dc682ef183c62e861318b2184462d8afb0672096a080c71f0a72069a078c3bd1836303c1e08c3281bf544c1684073820200740548bdd1f5a2ce40bb8bfb079e021c56c8147029e0f4c5f38a711702031c03980df19623c7c078839502e22f8a0bbc01d0202))))) (q (q (q (ReplayFast.packedGroup 6 0x169c30588790c1e184c63f86e9041d00fe07e86150c1e015c639861318fe54c401f40fd8c1e015c30a8c730c2631fc05280910b4a171202bc0470122018400584910952007407e86a100ad036e254849101163b1205bc0a5008e024403080090c2a184c3078b6316e22da44a8842716da153426b8aa709861402052c0470122183c06d80b7014a2d8a06dc091003a183c54a80a58d42029205bc00b016603a406d800b016602da07ec6150c1e2da463980b31539036e0e38e02816f03a40288d40808f036c02880470c220814106874b0c1e02dc0fd8f27077603cc0528c8301d206bc20081f516162a541228177080620643cb836081e7024400483cd01f902de05b80f30c1e184451d8009012203f61ab87c081e7002405b80910bea1cd41d040b781b6183c06485f50f76024403080b7001503260488061001618443078c83016f124425480579d8a130c2288eae80a3032402b805101e6024c004800b00c212442548ec50e6a21dc30580b703de01546dd837281e7015c30787bb019302dc02b80510012184c307855b0aaa024c2d985b50eaa086c0798c7e816f015c02880090c22183c05b855b0126320a05bc6110c1e015c64c8061013f109c6414057812213d4028800900ae156c04986150c26027c19c8c6e813f014400480570ab6024c30a861118e1024e030800b0922129c75f405780a20244030800b00ae124425480b680af015c48b80a280af184402b40518126014404f80a3a74e021a049c09f0116029430a860f18e60244262800901264b442d8822a81270244261809f0116029426b853280a3027c04580a50c26183c049805118fd024e04f808b014a024430a8611012613d419c8c708127007402c80090aaa027c04580a501221854308860f18e6320c26184770125014600e80910016185430984f5274e014204fc0090122028c26282e10ab6027a051c0090ab61f3405184d70191028e05180db88f20242051c0910146188c0b940c980c218543098c89084e31ba052c061001612a42538ee8813f1b7c08b83f68123024403040719b4e0d646ce406180120184038842b106a005437986d906021912038c061001601c404f82e51bee029405bc6a11d890296004855d1abe133c75f81c70956533466a80f500061e2c3e38bb11b39027e004855d014a3504267809f1ad902960048615099e10ac290855106b23b6c282884d10620e7c8288ee9058e3772038c00900c2157400584cf0856105c2908071014a0d6424a8438814b18446af8e5d1b3a060475d40718c22369c6b68e6b03023b6a030c0611d1e0ec40058469095601c204fc49501d101861d8806100e31a8474a40618762002c00e80611b2201c466592cd013e1314ab7409f803a4b34503822b001101c600e83b10c2a183c6f982a301ea298c27a8a6680c339f42378d910c2a0e7c41488850c964b7a02bcc770b2a2c22028cb6718de02cc54c403f816e582a01dc55d1ced00be2ae8008801700240058cf101fa1574683400b801634440178d0702820bfa005c02f1a0e00fc005852102f6022c693402f8016148400486130c1e154468e850510962154a668cad03221662005c42b1a0e00fc0058d210a7600bc01d8346805f10ac0a18d068017002400584cf1a0d002e29f800b1a0e00fc0178cad068e341c01dc2ff0076349c0bd812b1a2100ee35082fe805f002c22f8d068017133c004c00b085600bc028808b1a4e002c01d80090a42015c68e854b1a420294688890d1a161164a668cac80af00bc028805719e20024308831319e9015e216800a80a34e940054029aba23aaa005c009001600a40289132805300a4028c45f00a100a6014800b005e022c00486110c1e341c74a8e8f0e3e029473e80570f7e218c2f581b70c820a5c6a94057805e341c004808b1d2a002c74780a51cfa1c7c01486110c1e01842f581b70c82354c02b80c911310186004808b1d2a002c74780a51cfa00bc6838051005221ac43487c9112e015c32081eb05a9015e00487710076022c74a800b1d1e029473e871f00a21854308860f1aa6015c73b84c30ad2323464585c1191d015e30a861300ae110431a809f250901460148059001600bc04580090c22183c0288d071d2a3a3c665871f00c2029473e8209036e01c42f58d5310d603263e48296814b124c7b740718c22183c0db81d703c617ac12788631052212409e8503020e3a22030c0510016079a028c0090a7a014202fc06100be0e72028c07100520164005808b001201447748cdf014a35b46d3804102f63afc04d864103d6075c0f187451cd6095c390834902b630ca052c08b00163ba401d803f02f63afc09583bc80a3022c02880c719c90146004803b034e04044318041105201442288cb71b3a04ac6cb40718012002c0178d210a86055c0208cf48053002c01480c900e200ec04580da80e300bc0524029805200ec017807108be341c6a9811302160124aaa821c85ab41146c841e7a2660022080c64d0201069e2528e4881b7044465e80db01d1055e004864d005e022c6938d21020312942958e48805304fc005803b0116183c0708569005206449d68c790192031c06dccdf094a3392064c03b005e341c0888cca805318543078b1909ee2c3a005c03b00121844309860f0202069c06480db1aa615040058111199606440148b19163e) (ReplayFast.packedGroup 6 0x4a34045801d00b2019434f844907e621b422582f3041e180c160822d0e260cec30083eb07aa1cac5c7838d0bad0196946801d00da01a4032806f29e63eb41fa800f004e4e9c2bd839703c2040203ec01d0116021403e80f30d3e039408380ef81de0ac2079c0f31e1a1154784410780fa03947e2844d003a021402c8645001609cc08781d3020e11647f082a31fe5041e77f81a303fd03ce2308459204d039600e805901ca231400586f9072e01f4322809b041e1c3c3d9808b0d460b4416b8fad080e00842b381b50521039600e808501160b4415e866f077e0a34120814d07d101f6072808b01e601f4a82844b0dd2083c077807d003a016437492130116002c37c83970c2e20d4008840880fb007402c88170d221124036807c81e703cc347869128ca341422241018dd6007402c8465223e1ff4225801b058103ce04582d101af007402c82b10e261bac116866f0652191418392bb0ffa035c27240e5803a016404280e51e0e118422c901d20321a7caef80f30dd6119408080d707d6510417583070485040600e80851e0e185c7f7911f053a1132079c0e5003a02147838461203a577c34f84592032016490980271fde0eb437a8397053a11947d6832f0b2e0f72072c01d010a116c22f84511e1a3c2434f808b003a016407986eb056200bc38980fd0dee3c4c29e82d10652039207ec0270df20d7c17540f38d3e007402c9213004e1bdc37a8f1308ca14f407380e59e263c043558efb034609d43f640db83621cf2066c2d705a20f640f7950b066903261078713064502fe8459229244e172c91240b78c0606ea052c4210fcd01c6038845f08b2427a051c26f0a5e06447d984511f55027e0c8826e813718ec131404f8196013a04ac1970665024e1a0836880e33c8c2288f2480c31934aee405f85460a7482340578d6e1cc412e8057102e0ac202bc3db29b1014600e8059102d001e003877e808f001c3db4041800e1df201fc03f23be12648f3403f807e470424f91c4807f126c09c403b85d206a2017c707056100ae38382c880530fd4303400b85c21912004c1dd03a9001e00480c700c2001a004c0c7001232f40148009018e024c66083410326001c29f86130c1e0a84a5687c710ae1662004c45f000f01440058007274a39da003c00b008e0ec4003843d1995001e0238df3008e3644004802903221bdc71e82a5068200c41d8800b0c26183ca5687bf0f8e1f14414879d10ae200468a859907263a24290853b07fa3a3c7298007058a11b2014c00b005200fc014802b0016078c0178008805700a400584d1001200ac017c55d076204b4005402b8056002c02480090c2a183c0f581ed00aa080c6bc8379005e3a241d88e8f0996148c0518c8c8057014401d800880530144005800900821ad402b80490aaa4ddc014807100560c3c04a85771cae07ac9d0402b8016012400485550d6a4ddc02f8059026654640154095801600242aa86b526ee0124028861501360264a19830f0aee574470e8eab1ba63a7c24688a680e3091c9d04029801600242aa8133005201c40f1928a8053002c00485550d6a4ddc02f805902664b440248051012a039401584ff00d214dc0144071801600242aa86b526ee017c0248071012e075c0664071801600242aa86b526ee017c02c8049040e2c6c3fd405f826601249d0838503ae078c05f88910306081a02bc00b078a017c038805681271bdc004407180a2356428f800a8083014400580411ab201c428f804100ad01c602083c50016017e088805788be32c2020c45f00ae0074038804100a2002c02f835d199e024c4578cd502f6022c67240938032024a02fc05128ce019402f82cc812701649f0809180da006c02481d703c605f202fc00b2592569c02f946680e314940638cdc80af0c2c02b806188be32da02bc051001604442e48d9680a3031c023845108b2332a023d3a5001500fe9d28d528017002c22880608017011c0488071007e188c0288061001608bc0958d590a7e015c2f685a50d4217742548eae80af0184023809100e200fc311822f0256002c02b84a901163aba038c00b00c2024c254803f012213d4038805100c2109430a8c6d09021582049c0470122018404584fa80e301440388060808f0144030809f008e01c629f85371ad9011e005809f0126011c7dc8829103e014403083b700e234ca023c09f01260144030800b0c22183c75f8d5f008e071c2f4886710460edc6ce409f807e027c2f6805100c2002c05b849101d2029429f8d40814b002c0308491007e024430a80a4816f00fc04f85ed012201840058615008e03cc76284a9014b13d4636409f8016018406d8057807e024430a861109ea31c2023c05100c214fc6af403f80c21844307803f013e1844307803f19321844307803f00c2002c64184a7014a011c02b40a5812218443078615007e32542618613193e018400483bd0a9a135a023c03f008e0024308860f1906201404940578c22183c30a803f0192325201fc6150c1e015c639861318fe02dc05285bd01220024362874f0e9603f401f84c902024f9c95d8c4f1882041c2f98c87078e1ca44518803026e0c2461441078122011c05286130c1e015c63f803f0c2a31cc264810101fa182c1f6870b0dd2087a080c5a70aea083a01fc6150c1e015c6398a0d014a011c004803f0a9a)) (q (ReplayFast.packedGroup 6 0x1a8441a8011274a08ac0068dc1009d037634f86a1274a03cc06b841108f21a7c3508835001e4e9498e821508161be400682f3051e0f4c168850709b9036618185ae81af1a8441a8011274a0b5c16880d70d3e090206bc00d075500ae1188bb700562f42052c20f07520caa038c3152276415489c910f097e44d2011cd5117a6177c5e2400d8d26007402c808b25ea00240068023094203bc06c40238d260904038802d072a0bb4337802280e3007402c86930dea11941d6808b25ea002460286930482003404592f52606008c33793710bed008e00e80590d260904389874d01164bd40118260801b1a4c00e805901ba090403882ed0cde191418386f508ca0eb4389832905561bdc04592f509be031c052802d1f5a18140868087033e003406b801b1eea15bc18140d7974e2f1c18f8b2b2b3e2e7a052c0dd072e01c606e839506a6007402c869304821c4c37a84650dee0eb43a6808b25ea002406f82bb01ae19bc19480e5083a191417483550d4a01c404381db274e0a1a038c42b018e42fc0788189014a01c41f39287036e05e49a040df811603d497a40dd8d26007402c80d90dd600bc15886f90d661b7a06cc69301ba0bb204ec3fb023a0bec04e40b19f8a4aec1cd9599010202c40ba409b855a0f5a049c47f01d1019e13688a50ea20d8a032d25300f5002e37983010015006e00e80590036031c0338215048a0934049857b0d42002403283950dea101c1d6824108ca1c4c073860702ce026c90985d681371374257823305a50196049801d00ce09342bd80590036031c04d80df04be0a3414786eb0032019204dc0c704be484c06c9440812714c400d4067803614c498e9275081e007402c801b018e3eb41f086a109ea1a4400482410e26181c0b382d1075e1c4200dc09b08164cdc20880e307a6007402c80c704be5064146828f0dd639d400d823f00ce1d2434f828b0a22024c15182a708ae4412049c0fd01260dfa07ecf3b1e6a3c52071c09b01bf4c7410a8693270603761df801d00b20af40ce409b803a0164045839501361b3414682910cfe1ac4351824101c6006c004871306360b5a04dc01d011612e404d40a1a43a03a204dc08b003a031c06e86f5072a007402c80090d3e0b4416b824108ca0284203866f004205cc04d864481bb18ac30640c986de03a2027c08b01a900ee08080dd018e0dec064802707ca037c08380fd0512042415d804f0075042615886eb05de0dd414980f502a503f637580fd088d041e080837b266e031c06480270d261a44347869b018a06b40b5833d059d0406063837b0192009c00e805907ca084c06f815101fa205c35b843681fb1bac00e805905620a4c3898153065203d600482d081bf0dec99b831881bb03741bd9337018e0324013801d00b20c64a8c86eb051e1a4c1f986f881bb0dec99b80c70192009c0ae815b06321bac00e805909420784110841e81930dec99b80c9003a016404593a5085620d416b84a1002603741ec8bd681930dec064869f0d42037c37593a50df203ce1df82d081bf541414840c9a74a022c97a86a3051e1a3c00c95788147028c2cb8ab4814703a45b18ab5003a295c03a80a316ca03245ad84e901a62ca406f8b550ed60e3c9dc40df81922d6c00e8a5709d22ad403a823701d24c142c78b5f16521e3c3ef802d166e07cc2b98b4c81932ad427a94bb0d22084c10a9397127e163c5af86e90602008a051c93f0146189404587070d3e08ac2c440a3956a17e42ca8b5c8133471c10591be80c7018c28a8a66812303d43c0406f85420d04a56406d81ea4a82034c4d901d100ae2ec8bce80130024045801d00b24e9434f80690056090437a86f70b421c4c15f806f08f20a6c25784dd281e085411182cf2c16047c0fe806d01be54a2037d3a500561bdc00e869f0dea01a42908009260654a4a7a959b03fa0b04211806f1e8200f4038406f80f63d0403880a50e8e3d84051402b80d21a7c9d2808b003a0164250806f08f217dc042841129e6009c14782c900560af42d0959480df007402c8069094218ec34f93a5001202440c740698d3e4e94045801d00b201a404280c9004e090437a83ad0b421c4c04c80fd01e601ba07ecfad0c123842079c2c526a20e5a04cc08b072a01bc04c80e480df01bc16740e5a81e0ca439640c9803a01a427a80850d3e01641f993a50012022c079828f052200ac7b284730b8e032416280e481e701ac9d394f281cb4d4434f801d00b20fcc37582b11f8a11943898355217e03c40c440c9803a01641678109122a119437c822d072a01be1f380df274d01a634f8009003a016423c829b00d201bc06486e701222312034c0090d3e11e400e805907e64e9406394590536022c00e8059004e090437a83ad0b421c4ca0780c90c020b3c26e82150446047cb0580e100e601a40dc409180de0c04263937f0dd60bbc146406f89ba26f4233406d8abe0c1c2864069803a175c0ac82f700f5019e146841f0c35019603380c909b900a6188853b20dd002600e80092b360074004805903c6075c048817309960864097400980120074014930309ea562a014c009003a01642bd847909964e9428f80650dee0eb412085690aca1c4cb06802880cb009c07e806f0eaa0b22004c065251a022c00e9529003610f47d6925305e6112c07e817f072e002406b82ce80cb) (ReplayFast.packedGroup 6 0x3d43154021872a020c016824d0dea0324a5d862b0c8a1a7c183802b2a7e0082041c283001a022c06486450dee1bd400e80630136002434f8095005609cc14f950b01f204ea031c083001a018a041c00d10fa031c04581690d460b5c57e82cf0ada1a3c02893a5262a0b0c07881b301d2164c98f82a30046113425b86010401018e04581690d4615b40318407072a02741e9831d015e020a04ec0c7003a016437b86f5011605a4351856d00a203c4074806307c20f7c1ca83d3003603e4146832f004645f47dd80750e7603642428a690f520b7a031c0f1003a0ddc0318597013902d6a2081628057007402c86f508c9008e03983e500e600ac3458022805716f405a8e1100e602d42de802b035e09142bc805507be234205ac0b501b603fe00e828081b702d406d85d9069e00742ec8a6701fe003403140ff975e1dacb0188190f2e03fc0068b8281ff2ebc42f807515a1036e03993030c8502d6981807381fe01cc0e280b51666173406d8b2e816b03fc03985e50b9e02d45e840ff80e610fc59585e5178d02d603981c5016a036e558859b0b1e043205ac073038a1794569859b0b1e040a039c10f0222178403981e5178a1a1405a4073882a16f408885e10b9e045c06d8a65016613bc9f786251596084410a84f500ea4ebc5de84632552034c07f878f107e505c9c1807281b7045c38593ef04224a4436e80da822f2f0cb088acf00b2163c5e486dd029a044e34f83ac822304445588595165504460878b310b7a189c1098ab11252163c59686e92a9e1c1c157410f8bb6165c558410d965a0ce4597410397a20ce45e640558012031c08181eb00aa21cc06182028207078c024837902ca02bc2bf40fb8dee04d2076c2710105038e1e78102816b1b7431440af803a03b2053c38b06e1017e02f905881370a04142408fa606028a012c025011e0f8404780250d0a12b4012840f0422023c571939f014602bc1e18af726de0aaca028ad703960f5c9a88b0b0816007452880e9014e54a4743958316061a4404d40af804a4e7c047871b15c600740748685237219ec4458825095a02d4871959b274a3dac019814f235e052c44e408f804a023c00e80d7010a03a45868ae3015e091427e80a2815f023c2078024811f2c345718025003a2944074808f161600b41268ad701a202bc563808501ae038c3658b05260618aca5d810f0146137c5818aed2c4e1512071c0e91ef102be012808f0f062c2a047cb0d15c6009400e8a5107be0f4c0518af709e61ea2012c16b015e009498180e30146007406b8085158e2bec528890b01d2023c57183c9065a20643cb88110bf62c0c34884f5294e09dc232862508c616ac57b85bd27aa2c22071c01d01ae021437586f5003e023e00a808e815f2bec58580fb01c602ba07dc01d14a203a4348869f160613ac07840af803a2944279890b01d208b41078465161a1c4c57b81cd07824ec2012cb05015e2c14215801d01ae02140748025276e03ec0b5808e81f71bdc9ae40258856007406b8ac714a22bec11e890b01d22c343b5816b080a11c440c826b0f2e063c2fd8b0309ea09dc31293cb0049039e0748534802b025421580150c4a155c37c8095011615c200ac835002a10ac21694cd012a03ec20b86d9021a04442b688bf001622fc073411181ca10bc571410d8baa08ea07dc14d0475038e374823a819b193c325928081030b6414740658496057a022cf7508be4712007c08b001a044c02482d705a200441d580c904821bd406680130212038c00a8087001e153c3618644801f0204022804d001e01942bd95cc80cb019431240cd8226012416b837b0102013400a8011001e03ec0ec81ef0199038e37b8112819b0b44155818b07b20f7c1f283bb0be20eaca85863b099a16e40718c57189a2c1463b8239074e0ffa064c66b0cde0902040c0810d42012402680c9001a0332064c11100920324154804905ae0b4400883ab0102043434f82b08223012416882d7021a005400883db045200ba084c27f0c760462040c08b010103260898395021902060228049022604340268011001e0b5c08481ef072a0b4416b80c9032e0ae404085a88193044408483e705860324399836c82270114026800f01bb037401341118ce20282086c00f02220134022810c8223022c088804905ae0f4c1688011001a0eacabe824082230e5c022804d001e04361488026811f023c7818027003a042ea7980dc811f3e1c7b4808f19521a84074849d1f19023e053808f1ed20b1c36980e8821309e407440ed8d261a4407641078a4210c2080c4a51eed03f607480f080af1adc02b86de81e303c483980fd299a3dcc0188107235a04048f090eb05960a2ca5687c70f3a345420b91da820f040437b91e0820303f4a6690eb01e241cc1a68f73032204041458abe820303c483990eb1ee60644327834d0a820404287841b1b6a0fc4091812723b6468c9739539042e0882080c0f120e60644875864f069a00f42a0818d23b60e448d181270a52532a07ed1c108be031c7b940f1818e10b4ae540ef8c9e0d0ca61826681cf436c26a833e81cb065424540e38a42579c9ad84b081bf0f8c9bf40dd801a0a3a06bc3170b0a2b1a04ac0df01ba1a7c06b86a1106a004c008800f299a10b49d2800d009e0a3c168825f07560ac404a831902aa0c941a240df8d3e))) (q (q (ReplayFast.packedGroup 6 0xe13b8002801f064401240038ada11e4000c0c70006003c000808b003a0b5c085850e8007003c00186f708f60a2c00693ce8007000c0658013003a008c010927f03be07a416e800f08fa00340624021801e0134010800300020c5401182b30f8e1e740db8013003a00ec01c814f24863f2403c83f91f2d00ee007804d011600840018001062a008c15987c70f3a06dc009801d24fa42e47e4807907f23ef201cc00f009a022c010800300020c5401182b30f86221c3e28881084a497caf480c300260264390805d0cb2160433d8549015a42d2011c08b0042000c0008315001e0134212925f2bd20f940db8013226e44ec89c910f20aa01c401181df0e4206fc28c8c33225643ec2fa943f25cd008602a8002801f00040078021003a03c401c86f7001a031c04e40398002022c06a808b0002028401d82cf0072003406495148073022c00082cf057203c4000800f004200e201dc0a10116054c0788057007656e4024403b81420004007801700ae008401d921124b6144a02bc01d29e654dc06e4053803a0164064864480930004205800f00730c54192402387724152007c00101160b5c00781ed003a0124000808b0bf9003e076800f0092004c22f84511f763d1c937401381fa022c011804d094a44e4011804d094a16f401c400381160b5c000c08b0002014c02b80c700de000c89c80b9226e3d1489d929b0ea6222c3c5882500c2004c03680f08007014c03780c700ae022c06f80cd009a4e743e3878b00d6008c00981c70006162c1a68547017501ae02980df009a01bc03a80011c4e014c0638001003a03d2029c001011602bc07e80c708be01aa01cc0f1011649f401182a3018e3ef2009c08b001e533403a851d009a000485b90552172138c2294001807203c400980c70002022c00e80531f7a3ca403a869d084a3ed417384bb1eb65744243405381b200e600980c70002022c02b800d00de037c01c80cd001e013403a826521723ca422987c3110e21fc8568327216a149c35480ef017e0b44a8592a90d2200aa009c0c70002415403a842528a500060638000800b014c092876e800303f404580131f7a02ac02b806f22724a0406680df069a225402687c70f3a06442a0800501660002009c013015704fc00e81f129e602ac37b808b274a005c25d85a90892180c13d40ab81ba0034a70828f018202aa009c0570952003c037800d0116007402c842b106a152c00880130212120a06fc4250143031c04580f102d20b4405080df09750276072811c80df007402c808b05a2031c03786b707661912037c0f10dee06640458571013a10b4072842f157d015e02b80c71e19017696c80990f8a18dc30f405788be407403a8fd300ae0644a668f0c80af022c81d80751fa6015c81e804d1fca106c3e3879d0b2215046818127200200140db87c51102215c12d9037203a0e1c38d871f2072152c28d856b1812166202bd01d00ea3f4c7f286f720160d0402b8dbf01f5015e80e804d0252049c07b80f9206e4004285805700ba3c3480981910dee402c07883fd00de0dac3e2405d80ba407207dc04d0b06064c37b900a81f304a4093903720021544acc40f7824604a446f903680a301442bf40f581ee296a076c42500e9036e0b6816f0ef10266390809881b34e9422f800e81733f9489c84ab226d02be9d2800e815b523c83890b681233dd40808f6c80f7025403d4075885a003a026c00f00ea5334287809111c619fc12c86f701160134241813106ca30f442380ad01d9024607894cd033101d6006800f00ea031c07882a30516143c79486f7051a3efc1a98365112a089c7c04075a0aa5334145850f1e8a147437b828d22760d4c1b2819125a643ea007c00d001e0dec1be8e152882009a007d21922320df470a9441089e02441be8e151f460644850800f00661bdc930801d00ea16542cb852f14ce47f49e58c3c81230df4a209173223203c470a8fa301161bdc92f8091203a03c41be8e152882113c8b9801d157a047416d9199058a0082027d50505e61be2010c40b072a022c05780b9009e036497e83b50aca103c01093510426006c55380fb03a20e0a06cc0af01720cc49a8801d018e02bc05c80d901b6148407a801b1c3503d678d8f791ece1d1c79b40db803a03649a8808b1cc2006c7bb8f791ed61c841418b2281731bdc20540afa69a022c9cf825281570394ae48abe813b1bdc013800d088d026e824907720ea168c83740998c9619da042c08b059d01ae8fb8fbc80cb165401240438dd60a3200bc043005e022c00b9427051e0064146801d00b21624375806b00c9005e00e8059002e1a3c04c4043803a0164383808b008600bc04286a30d221a3c00b819d0f464e9425d844507c2139a04cc01d00b21c1c1154093a5d209a2021c099011600bc3518169008610acb0880628087031c34795cd0976010c0494099811600bc00e8059017100be34f801d00b200bc00683ad018e021e1468095004d020e00e809a806b2ecc01a8079004900d608d8bb3018e009401a801d151d00d6074803518ae0e3c7b48a03086a31b427480d301e202ac0898c7a806b03a47d68149010e3c6a014c31100524712016c1a503f20262010c0211f5a00d2010cfad018e008401680c702c2182c85b84611e5900b60b0801d0012182c269844280430f347d680210116) (ReplayFast.packedGroup 5 0x56bc21a8c1900b213a40698ae1001e0d842c7878f183a216498183391682005c35d401385ee019a008c3210091003e006800f0012022c168808b001e0024009869f048200ac16b80610dea006c01780532a160c1c008953f0c06025425983348023003c34f801300560904a0780190022542c0458009018e112c41a80688027002434f801b018e07dc009401b811603ca009c2b1010d003e045800125ea05a4007801b06ee0bd417d805509c203a2007c001011600ec0744005800a07c400180092879000e045800902a6000a002d3a5000a00241be40058dee0014037808b00be4e94224844b002e02da002c0c700de0b1402f83bb007e003c0148065003a022400286f70116004c0168299006200d483b4031812a03c424f8488805b57dc7bb40138116167405180131eea3ddc78d84f9007a00b2009c08b0b3a00cc14c8013006241dc01690748063167401a802d2312175c8ea803123d100d68f5918b23ae4554018c0811aad00b613487bf105200b438f85d1231a539c8ec402d84d21f0c44392ab0d2a4612002c08b21de43b479b90d5209243a442782550062106424980a3038606f437b90f10c8e1c7c03f867d0b3e22143e98829000a0adc15a9509096a4de434687e3101601c409083a2805300a479b845f21c900a6014808b00860a5437b87b50ad2004c016803480870114014808b08be3ddc11286f709f1004e00987b500b5003e01f80c700de003c022808b0052026c03986ac801f00fc063806f058a022c032801d0096025c083804d00e6028c5d9800f0aa216d45db85d10dba2eea007c0431e6e003c82440438b3a015c27c8f791eee3d8c78d871f007a010a02bc59d006609943e18887001e41dc22984ed20c10136037803f0096041c00e8089018e0b1402e808b20ea43b48c491e71eea192c04f947f234a1efc3e982b707321d249738186807f4e9437b80e900de15a4070804d003600fa026c56901c2005c595804d171e2f1c01f8e1107a62f145d384f10f5100fe006806a807703fc27084ef0c06015a016c02d007e024401d88af239d00eeaf380750076412483a822520dd01d68e484a523d100ee01d88af039d00ee03984a5219a468414883530075007600e85b680e30074073400b879a002a037c01d2b3501b600e80d680d700740544065803a4742030c3cd0e25017e00e94f280bb0074a944059803a29d202bc01d14c5015600e8a6e809b00745324049803a2a12021c093039100ee35586db074900e6032803480430084045800905ad008e0218446804300847c9845b1f2d0086010808b1f3500867cb93a51e0a128c0748f6a8027145c27c834d00bd)) (q (ReplayFast.packedGroup 4 0xdc08a855d028900260078248800b003c13e4001800a031c006800f000202d4a20807a8003002400280c70d22009c04a800b0002136a005c00b009d000600280c70012009c04a8001002a000c04582152976020c7af84a300f9002600286910006022c015800d2b51001695485bb0007031c0048011000618ac03140038022001400980030021004e95782110022022c17c80850afe2bf4029957d0fd61302008c00900224e94013401185f20a3401186eb0df21adc02840078ba6031c0128049175601dc00880070de215f40748fc5002e10cc0098c55283205d406984e919420d841c4878f004220fc34380a480270614553869109ea0ac4183819b0cda529a008c0070afa091c98193a701624f2a003cc390afa01245d580390672316c0128011003e08dc0b88017000e2fa4009878f2606200c62f8c5b0146007415582b903563112009c0130f5615f401c833918b6009400b801918bd004e0128bab003e012461c81710fa215f401c8339002208dc62d800717d203a417c84df260a041462a80cf0d32510c178400787de03a4068801b020a137ca4180a30342011c00387e10ffe004a00dc7930f1e1ffc3ef80128033006c00c401d834230e41f7804910b201049df80d308c603ac62a401b81c6023a00ac015004d006657081c115c2) (q (ReplayFast.packedGroup 2 0x25400240098116000c00380010011001e012800b000e03a4000806d0006022c7bb8f711dfe3cdc20c865b011a094430c864b070219e411a80a701b6222a005c02501d20004001808b00da3ddc7b88eff001658847b6400b81d2022c0368f7700023dc432d80031dfe3eb405180251e6e186405e8381028e) (ReplayFast.packedGroup 0 0xc7000e0004001808b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30719 : (runProg 6 (evenMask 217) (s30719,get4 s30719 0) p30719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h120 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have good : Claims4 f s30719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,Z6964,(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4592 u102 102),Z7598,(R u15 Z727 15)⟩,⟨Z1629,(R Z5509 u90 90),Z1629,Z1629⟩,⟨(R Z2395 u102 102),(R Z6380 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3773,Z7098,(R (R Z190 u84 84) u100 100)⟩,⟨Z938,Z4834,Z7832,Z938⟩,⟨(R Z1922 u102 102),(R Z5806 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2781 120),Z6542,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z376,(R Z4070 u76 76),(R Z7227 u82 82),Z376⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5008 u76 76),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2084,Z6056,Z2084,Z2084⟩,⟨(R u63 Z3127 63),Z6718,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4338,Z7393,(R u79 Z555 79)⟩,⟨Z1397,(R Z5215 u84 84),Z1397,Z1397⟩,⟨(R Z2240 u108 108),(R (R Z6178 u82 82) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z6999,(R u65 Z28 65)⟩,⟨(R u79 Z750 79),Z4648,Z7660,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5538 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z6418,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z237 65),Z3868,Z7130,(R u65 Z237 65)⟩,⟨Z981,Z4884,Z981,Z981⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6572,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4106 u76 76),(R Z7256 u82 82),(R Z405 u88 88)⟩,⟨(R Z1285 u90 90),(R Z5050 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2136,Z6087,Z2136,Z2136⟩,⟨Z3195,Z6737,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4394 u90 90),(R Z7491 u88 88),(R u15 Z622 15)⟩,⟨Z1469,(R Z5243 u84 84),Z1469,Z1469⟩,⟨Z2316,(R Z6210 u82 82),Z2316,Z2316⟩,⟨Z3432,Z6840,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,Z7026,(R u1 Z45 1)⟩,⟨(R u15 Z768 15),Z4708,Z7710,(R u15 Z768 15)⟩,⟨Z1791,(R Z5621 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2537 113),Z6458,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3959,Z7169,(R u86 Z276 86)⟩,⟨(R u86 Z1059 86),(R (R Z4924 u76 76) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2003,Z5983,Z2003,Z2003⟩,⟨(R u113 Z2958 113),Z6616,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,(R Z4156 u102 102),(R Z7292 u82 82),Z460⟩,⟨Z1302,(R Z5104 u90 90),Z1302,Z1302⟩,⟨(R u44 Z2152 44),(R Z6115 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3226 u128 128),(R Z6755 u82 82),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z683,Z4450,(R Z7524 u88 88),Z683⟩,⟨Z1504,(R Z5292 u84 84),Z1504,Z1504⟩,⟨Z2350,Z6279,Z2350,Z2350⟩,⟨Z3489,Z6870,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R Z7068 u88 88),(R u65 Z116 65)⟩,⟨(R Z885 u22 22),(R (R Z4775 u84 84) u102 102),Z7753,(R Z885 u22 22)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5728,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2727 113),Z6506,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,(R (R Z7203 u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1142,(R (R Z4968 u76 76) u90 90),Z1142,Z1142⟩,⟨(R u36 Z2031 36),Z6016,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨(R Z507 u76 76),(R Z4210 u84 84),Z7333,(R Z507 u76 76)⟩,⟨Z1363,(R Z5160 u102 102),Z1363,Z1363⟩,⟨(R Z2184 u108 108),Z6142,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3259 127),Z6778,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z707,Z4510,(R Z7551 u88 88),Z707⟩,⟨(R u86 Z1541 86),(R Z5434 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2366,Z6342,Z2366,Z2366⟩,⟨Z3540,(R Z6908 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z6974,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R Z4600 u102 102),Z7622,(R u15 Z734 15)⟩,⟨(R Z1653 u88 88),(R Z5520 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2399 u102 102),(R Z6398 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z194,Z3814,Z7108,Z194⟩,⟨Z960,Z4852,Z960,Z960⟩,⟨Z1927,Z5817,Z1927,Z1927⟩,⟨(R u63 Z2820 63),Z6547,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z380,(R Z4080 u76 76),(R Z7236 u82 82),Z380⟩,⟨Z1236,(R (R Z5024 u76 76) u102 102),Z1236,Z1236⟩,⟨Z2108,Z6064,Z2108,Z2108⟩,⟨(R u127 Z3152 127),Z6722,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4354,(R Z7407 u88 88),Z567⟩,⟨Z1405,(R (R Z5224 u84 84) u90 90),Z1405,Z1405⟩,⟨(R u44 Z2246 44),(R Z6188 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7005,(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4656,Z7672,(R u79 Z754 79)⟩,⟨Z1737,(R (R Z5555 u90 90) u102 102),Z1737,Z1737⟩,⟨(R Z2504 u128 128),Z6428,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z249,Z3878,Z7137,Z249⟩,⟨(R Z995 u52 52),Z4890,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1943,Z5951,Z1943,Z1943⟩,⟨(R u49 Z2920 49),Z6580,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4122 u84 84),(R Z7264 u82 82),(R u1 Z415 1)⟩,⟨Z1290,(R (R Z5064 u84 84) u102 102),Z1290,Z1290⟩,⟨(R u44 Z2140 44),Z6096,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3200,Z6741,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R Z4402 u90 90),(R Z7502 u88 88),(R u79 Z645 79)⟩,⟨Z1480,(R Z5254 u84 84),Z1480,Z1480⟩,⟨Z2328,(R Z6220 u82 82),Z2328,Z2328⟩,⟨Z3452,Z6846,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R (R Z7039 u82 82) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R (R Z4734 u76 76) u84 84),Z7729,(R u79 Z792 79)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5659,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u49 Z2547 49),Z6466,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3980,(R Z7176 u82 82),(R u86 Z287 86)⟩,⟨(R u86 Z1112 86),(R (R Z4929 u76 76) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2009,Z5990,Z2009,Z2009⟩,⟨Z2983,Z6626,Z2983,Z2983⟩⟩,⟨⟨Z472,Z4164,(R Z7308 u88 88),Z472⟩,⟨Z1306,(R Z5114 u90 90),Z1306,Z1306⟩,⟨Z2156,Z6122,Z2156,Z2156⟩,⟨(R u63 Z3234 63),(R Z6760 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,Z4470,(R Z7530 u88 88),Z690⟩,⟨Z1512,(R Z5298 u84 84),Z1512,Z1512⟩,⟨Z2354,(R Z6294 u88 88),Z2354,Z2354⟩,⟨Z3496,(R Z6884 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R Z7082 u88 88),(R u65 Z127 65)⟩,⟨(R Z889 u22 22),(R Z4783 u84 84),Z7765,(R Z889 u22 22)⟩,⟨Z1880,Z5739,Z1880,Z1880⟩,⟨(R u113 Z2738 113),Z6518,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4026,(R (R Z7207 u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1167,(R (R Z4975 u76 76) u90 90),Z1167,Z1167⟩,⟨(R u36 Z2037 36),Z6026,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6695,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4226 u84 84),Z7344,(R (R Z511 u76 76) u90 90)⟩,⟨Z1371,Z5168,Z1371,Z1371⟩,⟨(R Z2188 u108 108),Z6148,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3267 63),(R Z6794 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,Z4522,(R Z7563 u88 88),Z712⟩,⟨Z1553,(R Z5455 u102 102),Z1553,Z1553⟩,⟨Z2370,(R Z6354 u88 88),Z2370,Z2370⟩,⟨Z3547,(R Z6915 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6984,(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4618 u102 102),Z7636,(R u79 Z742 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5526 u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6406,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3830,Z7119,(R u1 Z211 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4870 u102 102),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1931,Z5823,Z1931,Z1931⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6556,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z392,(R Z4092 u76 76),(R Z7244 u82 82),Z392⟩,⟨Z1247,(R Z5030 u76 76),Z1247,Z1247⟩,⟨Z2115,Z6071,Z2115,Z2115⟩,⟨(R u127 Z3163 127),Z6729,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4374 u90 90),Z7425,(R u44 Z580 44)⟩,⟨(R Z1418 u60 60),(R (R Z5229 u84 84) u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6195 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3393,Z6828,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z7012,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4676,Z7691,(R u15 Z760 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5568 u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2511 49),Z6442,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z260,Z3884,Z7148,Z260⟩,⟨(R Z1044 u22 22),(R (R Z4904 u76 76) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1948,Z5959,Z1948,Z1948⟩,⟨(R u113 Z2940 113),Z6596,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4136 u90 90),(R Z7270 u82 82),(R u65 Z440 65)⟩,⟨Z1294,(R Z5069 u84 84),Z1294,Z1294⟩,⟨Z2144,(R Z6102 u82 82),Z2144,Z2144⟩,⟨Z3210,Z6747,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),(R Z4420 u90 90),(R Z7513 u88 88),(R u79 Z657 79)⟩,⟨Z1494,(R Z5267 u84 84),Z1494,Z1494⟩,⟨Z2338,(R Z6231 u82 82),Z2338,Z2338⟩,⟨Z3458,Z6854,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R Z7043 u82 82),Z88⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4742 u76 76) u102 102),Z7740,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5692,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2551 49),Z6494,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3996 u90 90),(R Z7184 u82 82),(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4933 u76 76) u84 84),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2019,Z5996,Z2019,Z2019⟩,⟨(R Z2989 u60 60),Z6639,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z481,Z4174,(R Z7313 u88 88),Z481⟩,⟨Z1314,Z5134,Z1314,Z1314⟩,⟨Z2170,Z6130,Z2170,Z2170⟩,⟨(R u63 Z3241 63),Z6766,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,Z4482,(R Z7538 u88 88),Z695⟩,⟨(R Z1525 u22 22),(R Z5306 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2358,Z6311,Z2358,Z2358⟩,⟨Z3510,Z6892,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z7087 u88 88),Z141⟩,⟨Z924,Z4806,Z7796,Z924⟩,⟨Z1894,(R Z5791 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z6531,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z356,Z4036,(R (R Z7214 u82 82) u88 88),Z356⟩,⟨(R Z1180 u88 88),(R Z4985 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2045,Z6031,Z2045,Z2045⟩,⟨(R u127 Z3063 127),Z6700,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4238 u84 84),Z7354,(R u15 Z518 15)⟩,⟨Z1388,Z5179,Z1388,Z1388⟩,⟨(R u44 Z2198 44),Z6162,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3318,(R Z6798 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z717,Z4532,Z7569,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5474 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2378,(R Z6362 u88 88),Z2378,Z2378⟩,⟨Z3555,(R Z6949 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z6992,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),Z4628,Z7645,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5534 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6412,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,Z7124,(R u65 Z226 65)⟩,⟨Z973,Z4877,Z973,Z973⟩,⟨Z1935,Z5843,Z1935,Z1935⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z401,(R Z4096 u76 76),(R Z7250 u82 82),Z401⟩,⟨Z1274,(R Z5038 u76 76),Z1274,Z1274⟩,⟨Z2131,Z6076,Z2131,Z2131⟩,⟨Z3175,Z6733,Z3175,Z3175⟩⟩,⟨⟨Z618,(R (R Z4386 u90 90) u102 102),Z7446,Z618⟩,⟨Z1447,(R Z5236 u84 84),Z1447,Z1447⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6200 u82 82),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3412,Z6835,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,Z7018,(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4692,Z7698,(R u15 Z764 15)⟩,⟨(R u36 Z1772 36),(R Z5599 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2524 49),Z6452,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3927,Z7156,(R Z271 u22 22)⟩,⟨(R u86 Z1051 86),(R Z4917 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1989,(R Z5964 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6604,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4144,(R Z7276 u82 82),(R u65 Z449 65)⟩,⟨Z1298,Z5095,Z1298,Z1298⟩,⟨(R u44 Z2148 44),Z6108,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3222,(R Z6751 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z676,(R Z4434 u102 102),(R Z7520 u88 88),Z676⟩,⟨Z1499,(R (R Z5281 u84 84) u102 102),Z1499,Z1499⟩,⟨Z2345,Z6242,Z2345,Z2345⟩,⟨Z3464,Z6862,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R Z7054 u88 88),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4769 u84 84),Z7746,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5719 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2700,Z6500,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z4006,(R Z7193 u82 82),(R u15 Z320 15)⟩,⟨Z1129,(R Z4959 u76 76),Z1129,Z1129⟩,⟨Z2027,Z6004,Z2027,Z2027⟩,⟨(R u124 Z2994 124),Z6651,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z485,(R Z4194 u84 84),Z7322,Z485⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨Z2180,Z6135,Z2180,Z2180⟩,⟨(R u127 Z3255 127),Z6770,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z703,Z4494,(R Z7545 u88 88),Z703⟩,⟨(R u86 Z1534 86),(R Z5420 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2362,Z6323,Z2362,Z2362⟩,⟨Z3522,Z6900,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3764,(R Z7094 u88 88),(R u36 Z161 36)⟩,⟨Z934,(R Z4818 u90 90),Z7813,Z934⟩,⟨Z1913,(R Z5798 u102 102),Z1913,Z1913⟩,⟨(R (R Z2776 u22 22) u56 56),Z6536,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨Z369,(R (R Z4054 u76 76) u84 84),(R Z7218 u82 82),Z369⟩,⟨Z1190,(R Z4995 u76 76),Z1190,Z1190⟩,⟨(R u120 Z2066 120),(R Z6046 u88 88),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R u124 (R Z3120 u108 108) 124) u128 128),Z6713,(R (R u124 (R Z3120 u108 108) 124) u128 128),(R (R u124 (R Z3120 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u15 Z530 15),Z4322,Z7373,(R u15 Z530 15)⟩,⟨Z1393,(R (R Z5208 u84 84) u90 90),Z1393,Z1393⟩,⟨Z2235,(R Z6170 u82 82),Z2235,Z2235⟩,⟨Z3325,(R Z6805 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z721,Z4540,Z7587,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5490,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2386,(R Z6372 u88 88),Z2386,Z2386⟩,⟨Z3561,(R Z6955 u88 88),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z6970,(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4594 u102 102),Z7604,(R u15 Z728 15)⟩,⟨Z1630,(R Z5510 u90 90),Z1630,Z1630⟩,⟨(R Z2396 u102 102),(R Z6387 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3774,Z7100,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z939,(R Z4840 u102 102),Z7839,Z939⟩,⟨Z1923,(R Z5807 u102 102),Z1923,Z1923⟩,⟨(R u120 (R u86 Z2783 86) 120),Z6543,(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩⟩,⟨⟨Z377,(R Z4072 u76 76),(R Z7228 u82 82),Z377⟩,⟨(R (R Z1206 u22 22) u56 56),(R (R Z5021 u76 76) u102 102),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2104,Z6058,Z2104,Z2104⟩,⟨(R u63 Z3128 63),Z6719,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4342,(R Z7400 u88 88),(R u79 Z556 79)⟩,⟨Z1399,(R Z5218 u84 84),Z1399,Z1399⟩,⟨Z2241,(R Z6182 u82 82),Z2241,Z2241⟩,⟨Z3357,Z6817,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7000,(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4650,Z7665,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5541 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2495,Z6422,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z238 65),Z3873,Z7131,(R u65 Z238 65)⟩,⟨Z982,Z4885,Z982,Z982⟩,⟨Z1940,Z5865,Z1940,Z1940⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6574,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨Z406,(R Z4108 u76 76),(R Z7257 u82 82),Z406⟩,⟨(R Z1286 u90 90),(R Z5053 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2137 44),Z6088,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3196,Z6738,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z630 15),(R Z4396 u90 90),(R Z7494 u88 88),(R u15 Z630 15)⟩,⟨Z1470,(R Z5247 u84 84),Z1470,Z1470⟩,⟨Z2319,(R Z6212 u82 82),Z2319,Z2319⟩,⟨Z3434,Z6841,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7032,(R u65 Z62 65)⟩,⟨(R u79 Z786 79),Z4718,Z7714,(R u79 Z786 79)⟩,⟨Z1809,Z5639,Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z6460,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3974 u76 76),Z7172,(R u86 Z281 86)⟩,⟨Z1075,(R (R Z4925 u76 76) u84 84),Z1075,Z1075⟩,⟨Z2004,Z5984,Z2004,Z2004⟩,⟨Z2961,Z6622,Z2961,Z2961⟩⟩,⟨⟨Z462,Z4158,(R Z7293 u88 88),Z462⟩,⟨Z1303,(R (R Z5106 u90 90) u102 102),Z1303,Z1303⟩,⟨Z2153,Z6118,Z2153,Z2153⟩,⟨(R Z3227 u128 128),(R Z6756 u82 82),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z684,Z4454,(R Z7525 u88 88),Z684⟩,⟨Z1506,(R Z5293 u84 84),Z1506,Z1506⟩,⟨Z2351,Z6280,Z2351,Z2351⟩,⟨Z3491,Z6873,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,Z7073,(R u65 Z117 65)⟩,⟨(R Z886 u22 22),(R Z4776 u84 84),Z7755,(R Z886 u22 22)⟩,⟨Z1871,Z5732,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6507,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4020,(R (R Z7204 u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1153,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1153,Z1153⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨(R u63 Z3031 63),Z6671,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4212 u84 84),Z7334,(R (R Z508 u76 76) u90 90)⟩,⟨Z1366,(R Z5161 u102 102),Z1366,Z1366⟩,⟨(R Z2185 u108 108),Z6143,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3260 127),(R Z6779 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4512,(R Z7553 u88 88),Z708⟩,⟨Z1542,Z5436,Z1542,Z1542⟩,⟨Z2367,Z6346,Z2367,Z2367⟩,⟨Z3542,(R Z6909 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z6975,(R u1 Z12 1)⟩,⟨(R u15 Z735 15),(R Z4602 u102 102),Z7632,(R u15 Z735 15)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5521 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2400 u102 102),(R Z6399 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,Z7111,(R u1 Z200 1)⟩,⟨(R Z964 u84 84),Z4855,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,Z5818,Z1928,Z1928⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z383,(R (R Z4086 u76 76) u102 102),(R Z7237 u82 82),Z383⟩,⟨Z1238,(R (R Z5025 u76 76) u102 102),Z1238,Z1238⟩,⟨Z2110,Z6067,Z2110,Z2110⟩,⟨(R u127 Z3153 127),Z6723,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z568,Z4366,(R Z7409 u88 88),Z568⟩,⟨Z1406,(R (R (R Z5226 u84 84) u90 90) u102 102),Z1406,Z1406⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6190 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3378,Z6821,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7008,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z4658,Z7688,(R u79 Z755 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5558 u90 90) u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6434,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z251,Z3879,Z7144,Z251⟩,⟨Z1023,Z4894,Z1023,Z1023⟩,⟨Z1944,Z5954,Z1944,Z1944⟩,⟨(R u49 Z2921 49),Z6587,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4124 u84 84),(R Z7265 u82 82),(R u1 Z426 1)⟩,⟨Z1291,(R Z5066 u84 84),Z1291,Z1291⟩,⟨Z2141,Z6098,Z2141,Z2141⟩,⟨Z3201,Z6742,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4406 u90 90),(R Z7503 u88 88),(R u79 Z646 79)⟩,⟨Z1482,(R (R Z5259 u84 84) u102 102),Z1482,Z1482⟩,⟨Z2329,(R Z6226 u82 82),Z2329,Z2329⟩,⟨Z3454,Z6847,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,(R Z7040 u82 82),(R u65 Z68 65)⟩,⟨(R u79 Z793 79),(R Z4736 u76 76),Z7733,(R u79 Z793 79)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5662,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u49 Z2548 49),Z6486,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3982 u84 84),(R Z7177 u82 82),(R u86 Z290 86)⟩,⟨(R u86 Z1122 86),(R (R Z4930 u76 76) u84 84),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2010,Z5991,Z2010,Z2010⟩,⟨Z2984,Z6627,Z2984,Z2984⟩⟩,⟨⟨Z475,Z4168,(R Z7309 u88 88),Z475⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z2167,Z6124,Z2167,Z2167⟩,⟨(R u63 Z3235 63),(R Z6762 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,Z4472,(R Z7532 u88 88),Z691⟩,⟨Z1513,(R Z5299 u84 84),Z1513,Z1513⟩,⟨Z2355,Z6298,Z2355,Z2355⟩,⟨Z3498,(R Z6887 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,(R Z7083 u88 88),(R u65 Z128 65)⟩,⟨Z917,(R Z4799 u90 90),Z7768,Z917⟩,⟨Z1886,Z5749,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6519,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4028,(R (R Z7208 u82 82) u88 88),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),(R Z4980 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,Z6027,Z2039,Z2039⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6696,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z512,(R Z4228 u84 84),Z7345,Z512⟩,⟨Z1375,Z5173,Z1375,Z1375⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨(R u63 Z3268 63),(R Z6795 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,Z4524,(R Z7566 u88 88),Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5457,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2371,(R Z6356 u88 88),Z2371,Z2371⟩,⟨Z3548,(R Z6916 u82 82),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6985,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4620 u102 102),Z7642,(R u79 Z743 79)⟩,⟨Z1659,(R Z5528 u90 90),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6408,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,Z7120,(R u1 Z213 1)⟩,⟨(R Z969 u115 115),(R Z4871 u102 102),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1932,Z5824,Z1932,Z1932⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6562,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z394,(R Z4093 u76 76),(R Z7247 u82 82),Z394⟩,⟨Z1248,(R Z5031 u76 76),Z1248,Z1248⟩,⟨Z2116,Z6072,Z2116,Z2116⟩,⟨(R u127 Z3164 127),Z6730,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4376 u90 90),Z7426,(R u44 Z581 44)⟩,⟨(R Z1420 u60 60),(R (R Z5230 u84 84) u90 90),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u44 Z2255 44),(R Z6196 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3394,Z6829,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,Z7014,(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4678,Z7693,(R u15 Z761 15)⟩,⟨Z1765,(R Z5571 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2514 49),Z6446,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z262,Z3885,Z7151,Z262⟩,⟨(R Z1045 u22 22),(R Z4910 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1950,Z5960,Z1950,Z1950⟩,⟨(R u113 Z2943 113),Z6599,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R Z7271 u82 82),(R u65 Z441 65)⟩,⟨Z1295,(R Z5072 u84 84),Z1295,Z1295⟩,⟨Z2145,(R Z6103 u82 82),Z2145,Z2145⟩,⟨Z3213,(R Z6748 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),Z4422,(R Z7514 u88 88),(R u79 Z660 79)⟩,⟨Z1495,(R (R Z5278 u84 84) u102 102),Z1495,Z1495⟩,⟨Z2342,(R Z6232 u82 82),Z2342,Z2342⟩,⟨Z3460,Z6855,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R Z7044 u82 82),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4744 u76 76),Z7741,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),Z5704,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2606 49),Z6495,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3998,(R Z7186 u82 82),(R u15 Z309 15)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4936 u76 76) u84 84),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2022,Z5998,Z2022,Z2022⟩,⟨Z2990,Z6640,Z2990,Z2990⟩⟩,⟨⟨Z482,Z4176,(R Z7316 u88 88),Z482⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨Z2171,Z6131,Z2171,Z2171⟩,⟨(R u63 Z3247 63),Z6767,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,Z4484,(R Z7539 u88 88),Z696⟩,⟨(R u86 Z1528 86),(R Z5309 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2359,Z6315,Z2359,Z2359⟩,⟨Z3517,Z6894,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R Z7088 u88 88),Z158⟩,⟨Z925,Z4809,Z7799,Z925⟩,⟨Z1896,(R Z5792 u102 102),Z1896,Z1896⟩,⟨Z2750,Z6532,Z2750,Z2750⟩⟩,⟨⟨Z359,Z4046,(R Z7215 u82 82),Z359⟩,⟨Z1181,(R Z4987 u76 76),Z1181,Z1181⟩,⟨(R u36 Z2048 36),(R Z6034 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6710,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4250 u84 84),Z7355,(R u15 Z519 15)⟩,⟨Z1389,Z5183,Z1389,Z1389⟩,⟨Z2209,Z6163,Z2209,Z2209⟩,⟨Z3320,(R Z6799 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z718,Z4534,Z7571,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5477 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2380,(R Z6363 u88 88),Z2380,Z2380⟩,⟨Z3557,(R Z6950 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z6993,(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z4634,Z7646,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5535 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6414,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,Z7126,(R u65 Z227 65)⟩,⟨Z975,Z4878,Z975,Z975⟩,⟨Z1936,Z5846,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6567,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4098 u76 76),(R Z7251 u82 82),(R Z402 u88 88)⟩,⟨Z1277,(R Z5041 u76 76),Z1277,Z1277⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,⟨Z3177,(R Z6734 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4388 u90 90) u102 102),Z7460,(R u15 Z619 15)⟩,⟨Z1452,(R (R Z5238 u84 84) u102 102),Z1452,Z1452⟩,⟨Z2295,(R Z6202 u82 82),Z2295,Z2295⟩,⟨Z3417,Z6837,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z7020,(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4694,Z7701,(R u15 Z765 15)⟩,⟨(R u36 Z1773 36),Z5601,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2534 113),Z6454,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3930,Z7157,(R Z272 u22 22)⟩,⟨(R u86 Z1052 86),(R Z4920 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1999,(R Z5974 u88 88),Z1999,Z1999⟩,⟨(R u113 Z2953 113),Z6607,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7277 u82 82),(R u65 Z450 65)⟩,⟨Z1299,Z5098,Z1299,Z1299⟩,⟨(R u44 Z2149 44),Z6110,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3223,(R Z6752 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z677,Z4440,(R Z7521 u88 88),Z677⟩,⟨Z1500,(R (R Z5284 u84 84) u102 102),Z1500,Z1500⟩,⟨Z2347,Z6246,Z2347,Z2347⟩,⟨Z3465,Z6865,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7055,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4770 u84 84) u90 90),Z7747,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5720 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2706 49),Z6502,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4008,(R Z7194 u82 82),(R u79 Z328 79)⟩,⟨Z1130,(R Z4962 u76 76),Z1130,Z1130⟩,⟨Z2028,Z6006,Z2028,Z2028⟩,⟨Z2997,Z6659,Z2997,Z2997⟩⟩,⟨⟨Z492,(R (R Z4198 u84 84) u90 90),Z7324,Z492⟩,⟨Z1357,(R Z5157 u102 102),Z1357,Z1357⟩,⟨Z2181,Z6136,Z2181,Z2181⟩,⟨(R u127 Z3256 127),Z6772,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z704,Z4496,(R Z7546 u88 88),Z704⟩,⟨(R u86 Z1535 86),(R (R Z5422 u90 90) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2363,Z6334,Z2363,Z2363⟩,⟨Z3524,(R (R Z6903 u82 82) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z162,Z3765,Z7095,Z162⟩,⟨Z935,(R Z4820 u90 90),Z7817,Z935⟩,⟨(R Z1918 u102 102),(R Z5801 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2777 u22 22) u56 56),Z6538,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨Z372,(R Z4062 u76 76),(R Z7220 u82 82),Z372⟩,⟨Z1199,(R (R Z5003 u76 76) u102 102),Z1199,Z1199⟩,⟨(R u120 Z2076 120),Z6050,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3124,(R Z6714 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4326,Z7375,(R u15 Z531 15)⟩,⟨Z1394,(R Z5209 u84 84),Z1394,Z1394⟩,⟨(R Z2236 u108 108),(R Z6172 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,Z6806,Z3326,Z3326⟩⟩,⟨⟨Z722,Z4550,Z7588,Z722⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨Z2387,(R Z6374 u88 88),Z2387,Z2387⟩,⟨Z3566,(R Z6957 u88 88),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z6972,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4596 u102 102),Z7611,(R u15 Z730 15)⟩,⟨Z1631,(R Z5514 u90 90),Z1631,Z1631⟩,⟨Z2397,(R Z6388 u88 88),Z2397,Z2397⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3810,Z7101,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z940,(R Z4850 u102 102),Z940,Z940⟩,⟨Z1925,(R Z5810 u102 102),Z1925,Z1925⟩,⟨(R u120 (R u86 Z2794 86) 120),Z6544,(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩⟩,⟨⟨Z378,(R Z4076 u76 76),(R Z7229 u82 82),Z378⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R Z5022 u76 76) u102 102),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2105,Z6062,Z2105,Z2105⟩,⟨(R u63 Z3140 63),Z6720,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4348,(R Z7403 u88 88),(R u79 Z557 79)⟩,⟨Z1400,(R (R Z5222 u84 84) u90 90),Z1400,Z1400⟩,⟨(R u44 Z2243 44),(R Z6184 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7001,(R u65 Z30 65)⟩,⟨(R u79 Z752 79),Z4652,Z7667,(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5552 u90 90) u102 102),Z1712,Z1712⟩,⟨(R (R Z2501 u108 108) u128 128),Z6423,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,Z7133,(R u65 Z239 65)⟩,⟨Z984,Z4888,Z984,Z984⟩,⟨Z1941,Z5911,Z1941,Z1941⟩,⟨Z2912,Z6575,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z408 1),(R Z4118 u76 76),(R Z7258 u82 82),(R u1 Z408 1)⟩,⟨Z1287,(R (R Z5059 u84 84) u90 90),Z1287,Z1287⟩,⟨(R u44 Z2138 44),Z6094,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3198,Z6739,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z631 15),(R Z4398 u90 90),(R Z7497 u88 88),(R u15 Z631 15)⟩,⟨Z1471,(R (R Z5249 u84 84) u102 102),Z1471,Z1471⟩,⟨Z2326,(R Z6218 u82 82),Z2326,Z2326⟩,⟨Z3437,Z6842,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7036,(R u65 Z63 65)⟩,⟨(R u79 Z787 79),Z4720,Z7717,(R u79 Z787 79)⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z5654 u102 102),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6462,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩⟩,⟨⟨Z284,(R Z3976 u76 76),(R (R Z7174 u82 82) u88 88),Z284⟩,⟨(R u86 Z1110 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2006,Z5986,Z2006,Z2006⟩,⟨Z2965,Z6623,Z2965,Z2965⟩⟩,⟨⟨Z465,Z4160,Z7305,Z465⟩,⟨Z1304,(R Z5108 u90 90),Z1304,Z1304⟩,⟨Z2154,Z6119,Z2154,Z2154⟩,⟨(R Z3229 u128 128),(R Z6757 u82 82),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨Z688,Z4466,(R Z7527 u88 88),Z688⟩,⟨Z1507,(R Z5294 u84 84),Z1507,Z1507⟩,⟨Z2352,Z6290,Z2352,Z2352⟩,⟨Z3493,Z6880,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,Z7076,(R u65 Z118 65)⟩,⟨(R Z887 u22 22),(R Z4777 u84 84),Z7758,(R Z887 u22 22)⟩,⟨Z1873,Z5734,Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z6510,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4022,(R (R Z7205 u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1154,(R (R Z4972 u76 76) u90 90),Z1154,Z1154⟩,⟨Z2034,Z6023,Z2034,Z2034⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4218 u84 84) u102 102),Z7336,(R (R Z509 u76 76) u90 90)⟩,⟨Z1369,(R Z5164 u102 102),Z1369,Z1369⟩,⟨(R Z2186 u108 108),Z6146,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3261 127),Z6792,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,(R Z4518 u102 102),(R Z7556 u88 88),Z710⟩,⟨(R u86 Z1546 86),(R Z5445 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2368,Z6348,Z2368,Z2368⟩,⟨Z3545,(R Z6910 u82 82),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z6980,(R u1 Z18 1)⟩,⟨(R u15 Z739 15),(R Z4606 u102 102),Z7633,(R u15 Z739 15)⟩,⟨(R Z1655 u128 128),(R (R Z5523 u90 90) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2401,Z6402,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z201 1),Z3817,Z7112,(R u1 Z201 1)⟩,⟨(R (R Z965 u84 84) u115 115),(R Z4868 u102 102),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z1929,Z5819,Z1929,Z1929⟩,⟨(R u63 Z2826 63),Z6554,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z386,(R (R Z4088 u76 76) u102 102),(R Z7240 u82 82),Z386⟩,⟨Z1239,(R (R Z5028 u76 76) u102 102),Z1239,Z1239⟩,⟨Z2112,Z6068,Z2112,Z2112⟩,⟨(R u127 Z3154 127),Z6724,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4370 u90 90),(R Z7410 u88 88),(R u44 Z569 44)⟩,⟨Z1408,(R (R Z5227 u84 84) u90 90),Z1408,Z1408⟩,⟨(R u44 Z2249 44),(R Z6192 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3380,Z6822,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7009,Z35⟩,⟨(R u79 Z757 79),Z4660,Z7689,(R u79 Z757 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5562 u90 90),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2509 49),Z6435,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z256,Z3880,Z7145,Z256⟩,⟨Z1037,Z4897,Z1037,Z1037⟩,⟨Z1945,Z5955,Z1945,Z1945⟩,⟨(R u49 Z2929 49),Z6588,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R Z7266 u82 82),(R u65 Z434 65)⟩,⟨Z1292,(R Z5067 u84 84),Z1292,Z1292⟩,⟨Z2142,Z6099,Z2142,Z2142⟩,⟨Z3203,Z6744,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),(R Z4408 u90 90),(R Z7505 u88 88),(R u79 Z647 79)⟩,⟨Z1491,(R Z5261 u84 84),Z1491,Z1491⟩,⟨Z2330,(R Z6227 u82 82),Z2330,Z2330⟩,⟨Z3455,Z6848,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R Z7041 u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z794 79),(R (R Z4737 u76 76) u90 90),Z7734,(R u79 Z794 79)⟩,⟨(R Z1817 u115 115),(R Z5673 u102 102),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u49 Z2549 49),Z6488,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3990,(R Z7178 u82 82),(R Z295 u102 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z4931 u76 76) u84 84),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2015,Z5992,Z2015,Z2015⟩,⟨(R Z2986 u60 60),Z6628,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z476,Z4170,(R Z7310 u88 88),Z476⟩,⟨Z1308,(R Z5118 u102 102),Z1308,Z1308⟩,⟨Z2168,Z6126,Z2168,Z2168⟩,⟨(R u63 Z3238 63),(R Z6763 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,(R Z4478 u102 102),(R Z7535 u88 88),Z692⟩,⟨Z1516,(R Z5302 u84 84),Z1516,Z1516⟩,⟨Z2356,Z6306,Z2356,Z2356⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7084 u88 88),(R u65 Z129 65)⟩,⟨Z922,(R Z4804 u102 102),Z7775,Z922⟩,⟨Z1892,(R Z5789 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z6526,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z349,Z4030,(R (R Z7211 u82 82) u88 88),Z349⟩,⟨(R Z1177 u88 88),(R (R Z4982 u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2041 36),Z6028,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3056 127),Z6698,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4232 u84 84),Z7346,(R u15 Z513 15)⟩,⟨Z1376,Z5174,Z1376,Z1376⟩,⟨(R u44 Z2191 44),Z6155,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3274 63),(R Z6796 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z715,Z4528,Z7567,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5460,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2375,(R Z6358 u88 88),Z2375,Z2375⟩,⟨Z3550,Z6919,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6986,(R u65 Z22 65)⟩,⟨(R u79 Z744 79),Z4622,Z7643,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5531 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6410,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7121,(R u65 Z221 65)⟩,⟨Z971,(R Z4872 u102 102),Z971,Z971⟩,⟨Z1933,Z5828,Z1933,Z1933⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z397,(R Z4094 u76 76),(R Z7248 u82 82),Z397⟩,⟨Z1259,(R Z5032 u76 76),Z1259,Z1259⟩,⟨Z2121,Z6074,Z2121,Z2121⟩,⟨(R u127 Z3165 127),(R Z6731 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4378 u90 90),Z7427,(R u44 Z585 44)⟩,⟨(R u124 Z1427 124),(R (R Z5231 u84 84) u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6198 u82 82),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3395,Z6830,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7015,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4680,Z7695,(R u15 Z762 15)⟩,⟨(R u36 Z1770 36),(R Z5573 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2515 49),Z6448,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3915,Z7152,(R Z268 u22 22)⟩,⟨(R Z1046 u22 22),(R (R Z4912 u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1977,(R Z5962 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6600,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R Z7272 u82 82),(R u65 Z446 65)⟩,⟨Z1296,(R Z5088 u90 90),Z1296,Z1296⟩,⟨Z2146,(R Z6104 u82 82),Z2146,Z2146⟩,⟨Z3220,(R Z6749 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z669,Z4424,(R Z7515 u88 88),Z669⟩,⟨Z1496,(R (R Z5279 u84 84) u102 102),Z1496,Z1496⟩,⟨Z2343,(R Z6238 u88 88),Z2343,Z2343⟩,⟨Z3462,Z6856,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R Z7046 u82 82),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4751 u84 84),Z7742,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5717 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2608 49),Z6496,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4002,(R (R Z7188 u82 82) u88 88),(R u15 Z314 15)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4953 u76 76),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2024,Z5999,Z2024,Z2024⟩,⟨(R Z2991 u60 60),Z6647,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z483,Z4186,(R Z7318 u88 88),Z483⟩,⟨Z1343,(R Z5139 u102 102),Z1343,Z1343⟩,⟨Z2172,Z6132,Z2172,Z2172⟩,⟨(R u127 Z3253 127),Z6768,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,Z4488,(R Z7542 u88 88),Z697⟩,⟨Z1529,(R Z5418 u90 90),Z1529,Z1529⟩,⟨Z2360,Z6316,Z2360,Z2360⟩,⟨Z3519,Z6895,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3762,(R Z7091 u88 88),(R u36 Z159 36)⟩,⟨Z926,(R Z4815 u90 90),Z7801,Z926⟩,⟨Z1897,(R Z5796 u102 102),Z1897,Z1897⟩,⟨Z2753,Z6534,Z2753,Z2753⟩⟩,⟨⟨Z365,Z4048,(R Z7216 u82 82),Z365⟩,⟨Z1187,(R Z4991 u76 76),Z1187,Z1187⟩,⟨(R u120 Z2064 120),(R Z6035 u82 82),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6711,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4314 u90 90),Z7358,(R u15 Z524 15)⟩,⟨Z1390,Z5186,Z1390,Z1390⟩,⟨Z2229,Z6166,Z2229,Z2229⟩,⟨Z3321,(R Z6802 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z719,Z4536,Z7572,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5480 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2381,(R Z6370 u88 88),Z2381,Z2381⟩,⟨Z3559,(R Z6951 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z6994,(R u65 Z26 65)⟩,⟨(R u79 Z748 79),Z4636,Z7650,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5536 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6415,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7127,(R u65 Z232 65)⟩,⟨Z976,Z4879,Z976,Z976⟩,⟨Z1937,Z5849,Z1937,Z1937⟩,⟨(R u120 Z2888 120),Z6568,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4100 u76 76),(R Z7253 u82 82),(R Z403 u88 88)⟩,⟨(R Z1282 u90 90),(R Z5043 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2134,Z6079,Z2134,Z2134⟩,⟨Z3188,Z6735,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z620 15),(R Z4390 u90 90),Z7478,(R u15 Z620 15)⟩,⟨Z1464,(R Z5239 u84 84),Z1464,Z1464⟩,⟨Z2300,(R Z6203 u82 82),Z2300,Z2300⟩,⟨Z3418,Z6838,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,Z7021,(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4696,Z7706,(R u15 Z766 15)⟩,⟨Z1784,Z5607,Z1784,Z1784⟩,⟨(R u113 Z2535 113),Z6455,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3931,Z7159,(R Z273 u22 22)⟩,⟨(R u86 Z1053 86),(R (R Z4922 u76 76) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2001,(R Z5975 u88 88),Z2001,Z2001⟩,⟨(R u113 Z2955 113),Z6614,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4148,(R Z7282 u82 82),(R u65 Z452 65)⟩,⟨Z1300,(R Z5102 u90 90),Z1300,Z1300⟩,⟨(R u44 Z2150 44),Z6111,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3224 u128 128),(R Z6753 u82 82),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z678,Z4444,(R Z7522 u88 88),Z678⟩,⟨Z1501,(R Z5285 u84 84),Z1501,Z1501⟩,⟨Z2348,Z6255,Z2348,Z2348⟩,⟨Z3467,Z6867,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z113,Z3738,Z7057,Z113⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4772 u84 84),Z7750,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1831 36),(R Z5721 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2707 49),Z6503,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4014 u102 102),(R Z7196 u82 82),(R u79 Z331 79)⟩,⟨Z1135,(R (R Z4966 u76 76) u90 90),Z1135,Z1135⟩,⟨Z2029,Z6007,Z2029,Z2029⟩,⟨(R u124 Z3003 124),Z6660,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z503,(R Z4202 u84 84),Z7330,Z503⟩,⟨Z1361,(R Z5158 u102 102),Z1361,Z1361⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨(R u127 Z3257 127),Z6775,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z705,Z4498,(R Z7548 u88 88),Z705⟩,⟨Z1536,(R Z5424 u90 90),Z1536,Z1536⟩,⟨Z2364,Z6335,Z2364,Z2364⟩,⟨Z3525,(R Z6904 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3769,Z7096,(R (R Z188 u76 76) u84 84)⟩,⟨Z936,(R Z4822 u90 90),Z7828,Z936⟩,⟨(R Z1919 u102 102),(R Z5802 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2778 u22 22),Z6539,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z374,(R (R Z4066 u76 76) u90 90),(R Z7221 u82 82),Z374⟩,⟨(R Z1203 u22 22),(R Z5005 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6052,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3125 63),Z6715,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4328,Z7379,(R u79 Z550 79)⟩,⟨Z1395,(R Z5210 u84 84),Z1395,Z1395⟩,⟨(R Z2237 u108 108),(R Z6174 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3327,Z6808,Z3327,Z3327⟩⟩,⟨⟨Z723,Z4552,Z7590,Z723⟩,⟨Z1617,Z5495,Z1617,Z1617⟩,⟨Z2390,(R Z6378 u88 88),Z2390,Z2390⟩,⟨Z3572,(R Z6958 u88 88),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z6973,(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R Z4597 u102 102),Z7617,(R u15 Z732 15)⟩,⟨Z1644,(R Z5515 u90 90),Z1644,Z1644⟩,⟨(R Z2398 u102 102),(R Z6394 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3813,Z7106,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z941,Z4851,Z941,Z941⟩,⟨Z1926,(R Z5813 u102 102),Z1926,Z1926⟩,⟨Z2806,Z6546,Z2806,Z2806⟩⟩,⟨⟨Z379,(R Z4078 u76 76),(R Z7231 u82 82),Z379⟩,⟨Z1235,(R (R Z5023 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2107,Z6063,Z2107,Z2107⟩,⟨(R u127 Z3151 127),Z6721,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z7404 u88 88),(R Z562 u76 76)⟩,⟨Z1402,(R (R Z5223 u84 84) u90 90),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6186 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3373,Z6819,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7002,(R u65 Z31 65)⟩,⟨(R u79 Z753 79),Z4654,Z7671,(R u79 Z753 79)⟩,⟨(R u36 Z1723 36),(R (R Z5554 u90 90) u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6426,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z247,Z3875,Z7136,Z247⟩,⟨Z987,Z4889,Z987,Z987⟩,⟨Z1942,Z5915,Z1942,Z1942⟩,⟨(R u49 Z2914 49),Z6576,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4120 u76 76),(R Z7263 u82 82),(R u1 Z414 1)⟩,⟨Z1289,(R Z5062 u84 84),Z1289,Z1289⟩,⟨(R u44 Z2139 44),Z6095,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3199,Z6740,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),(R Z4400 u90 90),(R Z7500 u88 88),(R u15 Z634 15)⟩,⟨Z1478,(R Z5251 u84 84),Z1478,Z1478⟩,⟨Z2327,(R Z6219 u82 82),Z2327,Z2327⟩,⟨Z3451,Z6844,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7037 u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z788 79),(R Z4733 u76 76),Z7728,(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5656,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),Z6464,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3978,(R Z7175 u82 82),(R u86 Z285 86)⟩,⟨(R u86 Z1111 86),(R (R (R Z4928 u76 76) u84 84) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2007,Z5988,Z2007,Z2007⟩,⟨Z2972,Z6624,Z2972,Z2972⟩⟩,⟨⟨Z471,Z4162,(R Z7307 u88 88),Z471⟩,⟨Z1305,(R Z5111 u90 90),Z1305,Z1305⟩,⟨Z2155,Z6120,Z2155,Z2155⟩,⟨(R u63 Z3233 63),(R Z6758 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4468,(R Z7529 u88 88),Z689⟩,⟨Z1510,(R Z5297 u84 84),Z1510,Z1510⟩,⟨Z2353,Z6291,Z2353,Z2353⟩,⟨Z3495,Z6883,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,Z7081,(R u65 Z126 65)⟩,⟨Z888,(R Z4780 u84 84),Z7764,Z888⟩,⟨Z1879,Z5737,Z1879,Z1879⟩,⟨(R u113 Z2733 113),Z6512,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4024,(R (R Z7206 u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1155,(R (R Z4973 u76 76) u90 90),Z1155,Z1155⟩,⟨(R u36 Z2035 36),Z6025,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6694,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4220 u84 84) u102 102),Z7341,(R Z510 u90 90)⟩,⟨Z1370,Z5166,Z1370,Z1370⟩,⟨Z2187,Z6147,Z2187,Z2187⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6793 u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z711,(R Z4520 u102 102),(R Z7562 u88 88),Z711⟩,⟨(R Z1549 u90 90),Z5447,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2369,(R Z6350 u88 88),Z2369,Z2369⟩,⟨Z3546,(R Z6911 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,Z6983,(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4608 u102 102),Z7635,(R u15 Z741 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5525 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6404,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7118,(R u1 Z206 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4869 u102 102),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1930,Z5822,Z1930,Z1930⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6555,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z390,(R Z4090 u76 76),(R Z7241 u82 82),Z390⟩,⟨Z1241,(R Z5029 u76 76),Z1241,Z1241⟩,⟨Z2113,Z6070,Z2113,Z2113⟩,⟨(R u127 Z3162 127),Z6727,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4372 u90 90),Z7424,Z579⟩,⟨Z1411,(R (R Z5228 u84 84) u90 90),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6194 u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3392,Z6827,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7010,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4672,Z7690,(R u15 Z759 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5567 u90 90),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2510 49),Z6436,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z258,Z3881,Z7146,Z258⟩,⟨Z1038,Z4900,Z1038,Z1038⟩,⟨Z1946,Z5958,Z1946,Z1946⟩,⟨(R u49 Z2932 49),Z6595,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4134 u90 90),(R Z7268 u82 82),(R u65 Z437 65)⟩,⟨Z1293,(R Z5068 u84 84),Z1293,Z1293⟩,⟨Z2143,Z6100,Z2143,Z2143⟩,⟨Z3209,Z6746,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z648 79),(R Z4418 u90 90),(R Z7512 u88 88),(R u79 Z648 79)⟩,⟨Z1493,(R Z5264 u84 84),Z1493,Z1493⟩,⟨Z2331,(R Z6230 u82 82),Z2331,Z2331⟩,⟨Z3456,Z6849,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3703,(R Z7042 u82 82),(R Z87 u82 82)⟩,⟨Z811,(R Z4738 u76 76),Z7739,Z811⟩,⟨(R u36 Z1819 36),(R Z5676 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2550 49),Z6492,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z300,(R Z3994 u90 90),(R Z7181 u82 82),Z300⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z4932 u76 76) u84 84),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2016,Z5995,Z2016,Z2016⟩,⟨(R Z2988 u60 60),Z6631,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z478,Z4172,(R Z7312 u88 88),Z478⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨Z2169,Z6128,Z2169,Z2169⟩,⟨(R u63 Z3239 63),(R Z6765 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R Z4480 u102 102),(R Z7537 u88 88),Z694⟩,⟨Z1519,(R Z5303 u84 84),Z1519,Z1519⟩,⟨Z2357,Z6310,Z2357,Z2357⟩,⟨Z3501,Z6890,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7085 u88 88),(R u65 Z130 65)⟩,⟨Z923,Z4805,Z7778,Z923⟩,⟨Z1893,(R Z5790 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z6530,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z353,Z4034,(R (R Z7213 u82 82) u88 88),Z353⟩,⟨(R Z1179 u88 88),(R Z4984 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2043 36),Z6030,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3057 127),Z6699,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4234 u84 84),Z7349,(R u15 Z517 15)⟩,⟨Z1382,Z5177,Z1382,Z1382⟩,⟨(R u44 Z2197 44),Z6156,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3317,(R Z6797 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z716,Z4530,Z7568,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5463,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2377,(R Z6359 u88 88),Z2377,Z2377⟩,⟨Z3553,Z6922,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z6988,(R u65 Z23 65)⟩,⟨(R u79 Z745 79),Z4624,Z7644,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5533 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6411,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,Z7122,(R u65 Z225 65)⟩,⟨Z972,(R Z4875 u102 102),Z972,Z972⟩,⟨Z1934,Z5839,Z1934,Z1934⟩,⟨(R u127 Z2847 127),Z6564,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4095 u76 76),(R Z7249 u82 82),(R Z400 u88 88)⟩,⟨Z1260,(R Z5036 u76 76),Z1260,Z1260⟩,⟨Z2130,Z6075,Z2130,Z2130⟩,⟨(R u127 Z3166 127),Z6732,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,(R Z4380 u90 90),Z7440,Z586⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5234 u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6199 u82 82),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3397,Z6832,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7016,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4690,Z7697,(R u15 Z763 15)⟩,⟨(R u36 Z1771 36),(R Z5577 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2518 49),Z6450,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3919 u90 90),Z7154,(R Z270 u22 22)⟩,⟨(R Z1048 u22 22),(R Z4914 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1978,(R Z5963 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z6603,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R Z7274 u82 82),(R u65 Z447 65)⟩,⟨Z1297,(R Z5093 u102 102),Z1297,Z1297⟩,⟨(R u44 Z2147 44),Z6106,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3221,(R (R Z6750 u82 82) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z671,Z4426,(R Z7518 u88 88),Z671⟩,⟨Z1497,(R (R Z5280 u84 84) u102 102),Z1497,Z1497⟩,⟨Z2344,(R Z6239 u88 88),Z2344,Z2344⟩,⟨Z3463,Z6861,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R Z7052 u82 82),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4759 u102 102),Z7744,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1825 36),(R Z5718 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2610 49),Z6499,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4004,(R Z7191 u82 82),(R u15 Z317 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z4957 u76 76) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2025,Z6003,Z2025,Z2025⟩,⟨(R u124 Z2992 124),Z6650,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z484,Z4188,(R Z7319 u88 88),Z484⟩,⟨Z1355,Z5144,Z1355,Z1355⟩,⟨Z2179,Z6134,Z2179,Z2179⟩,⟨(R u127 Z3254 127),Z6769,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,Z4492,(R Z7544 u88 88),Z702⟩,⟨Z1530,(R Z5419 u90 90),Z1530,Z1530⟩,⟨Z2361,Z6318,Z2361,Z2361⟩,⟨Z3521,Z6897,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,(R Z7093 u88 88),(R u36 Z160 36)⟩,⟨Z927,(R (R Z4817 u90 90) u102 102),Z7807,Z927⟩,⟨Z1911,(R Z5797 u102 102),Z1911,Z1911⟩,⟨(R (R Z2775 u22 22) u56 56),Z6535,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z366,(R Z4052 u76 76),(R Z7217 u82 82),Z366⟩,⟨Z1188,(R (R Z4993 u76 76) u102 102),Z1188,Z1188⟩,⟨Z2065,Z6042,Z2065,Z2065⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6712,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4318,Z7360,(R u15 Z529 15)⟩,⟨Z1392,Z5189,Z1392,Z1392⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨Z3324,(R Z6804 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z720,Z4538,Z7577,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5481,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2384,(R Z6371 u88 88),Z2384,Z2384⟩,⟨Z3560,(R Z6952 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z6997,(R u65 Z27 65)⟩,⟨(R u79 Z749 79),Z4646,Z7652,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5537 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7128,(R u65 Z233 65)⟩,⟨Z978,Z4883,Z978,Z978⟩,⟨Z1938,Z5853,Z1938,Z1938⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6571,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4104 u76 76),(R Z7255 u82 82),(R Z404 u88 88)⟩,⟨(R Z1283 u90 90),(R Z5047 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,Z6086,Z2135,Z2135⟩,⟨Z3194,Z6736,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R Z4392 u90 90),(R Z7490 u88 88),(R u15 Z621 15)⟩,⟨Z1465,(R Z5240 u84 84),Z1465,Z1465⟩,⟨Z2303,(R Z6207 u82 82),Z2303,Z2303⟩,⟨Z3420,Z6839,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7023,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4706,Z7708,(R u15 Z767 15)⟩,⟨Z1785,(R Z5617 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2536 113),Z6456,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z275,(R Z3938 u102 102),Z7162,Z275⟩,⟨(R u86 Z1058 86),(R (R (R Z4923 u76 76) u84 84) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2002,Z5982,Z2002,Z2002⟩,⟨(R u113 Z2956 113),Z6615,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R Z4154 u102 102),(R Z7288 u82 82),Z459⟩,⟨Z1301,(R Z5103 u90 90),Z1301,Z1301⟩,⟨(R u44 Z2151 44),(R Z6114 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3225 u128 128),(R Z6754 u82 82),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z682,Z4448,(R Z7523 u88 88),Z682⟩,⟨Z1503,(R Z5288 u84 84),Z1503,Z1503⟩,⟨Z2349,Z6270,Z2349,Z2349⟩,⟨Z3488,Z6868,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,Z7066,(R u65 Z115 65)⟩,⟨Z878,(R Z4773 u84 84),Z7752,Z878⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5724 u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2719 49),Z6504,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4016 u102 102),(R (R Z7202 u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1136,(R (R Z4967 u76 76) u90 90),Z1136,Z1136⟩,⟨Z2030,Z6015,Z2030,Z2030⟩,⟨(R (R Z3016 u90 90) u114 114),Z6667,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4206 u84 84),Z7332,(R (R Z506 u76 76) u90 90)⟩,⟨Z1362,(R Z5159 u102 102),Z1362,Z1362⟩,⟨(R Z2183 u108 108),Z6139,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3258 127),Z6777,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4500,(R Z7550 u88 88),Z706⟩,⟨(R u86 Z1540 86),(R Z5430 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2365,Z6336,Z2365,Z2365⟩,⟨Z3536,(R Z6907 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3771,Z7097,(R (R Z189 u76 76) u100 100)⟩,⟨Z937,(R Z4829 u102 102),Z7829,Z937⟩,⟨(R Z1920 u102 102),(R Z5803 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2779 u22 22) u56 56),Z6540,(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨Z375,(R (R Z4068 u76 76) u90 90),(R Z7226 u82 82),Z375⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5006 u76 76),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u63 Z3126 63),(R Z6717 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4334 u102 102),Z7382,(R u79 Z551 79)⟩,⟨Z1396,(R (R Z5213 u84 84) u102 102),Z1396,Z1396⟩,⟨(R Z2238 u108 108),(R Z6175 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3342,Z6809,Z3342,Z3342⟩⟩,⟨⟨(R u15 Z726 15),(R Z4590 u102 102),Z7596,(R u15 Z726 15)⟩,⟨Z1627,Z5505,Z1627,Z1627⟩,⟨Z2393,(R Z6379 u88 88),Z2393,Z2393⟩,⟨Z3575,Z6959,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30719 ok30719)
