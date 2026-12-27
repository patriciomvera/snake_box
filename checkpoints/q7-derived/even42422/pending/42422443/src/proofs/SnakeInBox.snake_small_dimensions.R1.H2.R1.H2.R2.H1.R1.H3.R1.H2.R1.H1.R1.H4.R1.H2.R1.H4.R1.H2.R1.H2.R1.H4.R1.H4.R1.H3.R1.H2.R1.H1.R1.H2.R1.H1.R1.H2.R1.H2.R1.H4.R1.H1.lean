import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s20514 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922877850550356) (lf 90117) (lf 90117)) (node (lf 30239724199943) (lf 747674511742386188) (lf 30239724199943) (lf 30239724199943)) (lf 100949364644900102929465414) (lf 7986896947)) (node (node (lf 2885804043) (lf 138546786959400) (lf 2885804043) (lf 2885804043)) (node (lf 385069) (lf 7674611236765148987428) (lf 385069) (lf 385069)) (lf 51132995510293) (lf 9445872513899808129212)) (node (node (lf 117108257235091) (lf 9150539925943575281722) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639543) (lf 7231952432688632627242) (lf 8120639543) (lf 8120639543)) (lf 778319) (lf 3227941)) (node (node (lf 121508719730843) (lf 1062954527768805432) (lf 121508719730843) (lf 121508719730843)) (node (lf 43435608825863) (lf 8707800054874742849596) (lf 43435608825863) (lf 43435608825863)) (lf 16040927463) (lf 3490145))) (node (node (node (lf 1204363) (lf 1116971880479064080) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 846753703544717324) (lf 7046766631) (lf 7046766631)) (lf 62127843434569) (lf 16577880247)) (node (node (lf 702640716170477700) (lf 116555749425192) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 8707709969688055742500) (lf 1466419) (lf 1466419)) (lf 1108007568553951382) (lf 1958079)) (node (node (lf 12282175639) (lf 860290892316508172) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 8560118010396182773810) (lf 103916399648939) (lf 103916399648939)) (lf 876645) (lf 3424567)) (node (node (lf 221207) (lf 107764958265412) (lf 221207) (lf 221207)) (node (lf 44535120453701) (lf 120959433146436) (lf 44535120453701) (lf 44535120453701)) (lf 136904835915977) (lf 3506545))) (node (node (node (lf 10000375941) (lf 1134990677302935576) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 8707800028486463782924) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 114912791167120) (lf 1153058410315186360)) (node (node (lf 13892968591) (lf 100063074762796) (lf 13892968591) (lf 13892968591)) (node (lf 12685041829) (lf 127554355527716) (lf 12685041829) (lf 12685041829)) (lf 53332555817045) (lf 141304157634784)) (node (node (lf 12416458905) (lf 936853735786283028) (lf 12416458905) (lf 12416458905)) (node (lf 8389107741) (lf 108863999754296) (lf 8389107741) (lf 8389107741)) (lf 1892515) (lf 3293509)) (node (node (lf 1564815) (lf 14966997074) (lf 1564815) (lf 1564815)) (node (lf 7181393995) (lf 120959835799626) (lf 7181393995) (lf 7181393995)) (lf 15906726091) (lf 3359103))) (node (node (node (lf 13355901063) (lf 819740901605031964) (lf 13355901063) (lf 13355901063)) (node (lf 4094009357) (lf 8560226080294565445652) (lf 4094009357) (lf 4094009357)) (lf 120410819158163) (lf 70926889558125)) (node (node (lf 12013707411) (lf 138546787516460) (lf 12013707411) (lf 12013707411)) (node (lf 11437233557518980268054) (lf 8560136018197622521894) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 139103322218715) (lf 3326229)) (node (node (lf 14698373275) (lf 882810541734133802) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 7674728343549600366652) (lf 680003) (lf 680003)) (lf 7852564549) (lf 3162451)) (node (node (lf 303139) (lf 129755190820972) (lf 303139) (lf 303139)) (node (lf 7315628107) (lf 129757136912476) (lf 7315628107) (lf 7315628107)) (lf 138554371817700) (lf 10939662376)))) (node (node (node (node (lf 155655) (lf 79167790317584) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 7231952416195958210572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 131405666967755) (lf 16309182643)) (node (node (lf 11476770955) (lf 954863182198259752) (lf 11476770955) (lf 11476770955)) (node (lf 385041) (lf 765702104391434276) (lf 385041) (lf 385041)) (lf 121510330785941) (lf 2105591)) (node (node (lf 117108525703317) (lf 9150593980134220103758) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 7674692304856976687146) (lf 8120639513) (lf 8120639513)) (lf 1827023) (lf 3162407)) (node (node (lf 103914386137229) (lf 12819333180) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834057990151) (lf 1062952873937961020) (lf 47834057990151) (lf 47834057990151)) (lf 16040911015) (lf 3309923))) (node (node (node (lf 1597587) (lf 9150287705672744402968) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 107761535320076) (lf 7046897705) (lf 7046897705)) (lf 6510223433) (lf 2039929)) (node (node (lf 85771370446980) (lf 1135024762163740712) (lf 85771370446980) (lf 85771370446980)) (node (lf 11289920815357025861650) (lf 107763145932836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 51133398278219) (lf 8658067569)) (node (node (lf 12282159239) (lf 12818939916) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 8560226096787239862322) (lf 138001260109995) (lf 138001260109995)) (lf 942187) (lf 3522875)) (node (node (lf 1319067) (lf 1062972120894373958) (lf 1319067) (lf 1319067)) (node (lf 1477237857751474246) (lf 8707854102468317904964) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 128108541542600) (lf 3342709))) (node (node (node (lf 13221798021) (lf 954846691403137048) (lf 13221798021) (lf 13221798021)) (node (lf 4094009387) (lf 9396191244) (lf 4094009387) (lf 4094009387)) (lf 63227757764691) (lf 8389615675)) (node (node (lf 14026940559) (lf 1116994970222805036) (lf 14026940559) (lf 14026940559)) (node (lf 12685090965) (lf 1062939679798427684) (lf 12685090965) (lf 12685090965)) (lf 68725718605853) (lf 3252619)) (node (node (lf 1946378251) (lf 1062954525352886292) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021021) (lf 114361557975096) (lf 139100906021021) (lf 139100906021021)) (lf 1990851) (lf 3424585)) (node (node (lf 2214830105) (lf 1062964973599031378) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 8707908148962381332554) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846250155) (lf 3539327))) (node (node (node (lf 10268844165) (lf 9298113862040845713436) (lf 10268844165) (lf 10268844165)) (node (lf 59927477723173) (lf 8707908119275567382548) (lf 59927477723173) (lf 59927477723173)) (lf 8043744303020015894674) (lf 114852675792889672658288700)) (node (node (lf 12013756563) (lf 900815590502498350) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 8707745999584586399782) (lf 101717107859607) (lf 101717107859607)) (lf 123709890928797) (lf 3490073)) (node (node (lf 33537050976269) (lf 14966734898) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 8707746011679214305340) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3408215)) (node (node (lf 1351843) (lf 6272631652368769122316) (lf 1351843) (lf 1351843)) (node (lf 7315529797) (lf 1062977063193772136) (lf 7315529797) (lf 7315529797)) (lf 16040911023) (lf 107214061027372)))) (node (node (node (node (lf 1138821) (lf 79172353753104) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 8560117989505461846028) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8781650092566125297806) (lf 13724936101522781798484)) (node (node (lf 13624369291) (lf 102262098051112) (lf 13624369291) (lf 13624369291)) (node (lf 7583670313) (lf 7305739405685070168100) (lf 7583670313) (lf 7583670313)) (lf 120960574963860) (lf 2056439)) (node (node (lf 1237015) (lf 8265123247394833252438) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 846770196219133994) (lf 16711622809) (lf 16711622809)) (lf 12987084341976450596896) (lf 3326251)) (node (node (lf 6936696433977169445004) (lf 891820491177246788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 7674755369545411149892) (lf 118211393167559) (lf 118211393167559)) (lf 1908841) (lf 3228009))) (node (node (node (lf 4630618117) (lf 1008889885857480728) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 108861046964236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6510223377) (lf 13872528070710259515448)) (node (node (lf 5301723143) (lf 136347495825448) (lf 5301723143) (lf 5301723143)) (node (lf 12550824083) (lf 8560181053094384680996) (lf 12550824083) (lf 12550824083)) (lf 138003542139091) (lf 8658034785)) (node (node (lf 10330428900450345598996) (lf 860280997248581652) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 8560136028093227171896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1892581) (lf 3440961)) (node (node (lf 1826977) (lf 111063493148746) (lf 1826977) (lf 1826977)) (node (lf 14027399367) (lf 114362497499206) (lf 14027399367) (lf 14027399367)) (lf 1925227) (lf 3449251))) (node (node (node (lf 4765048839) (lf 1008892084880736284) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 8707601874500905631764) (lf 24741897609229) (lf 24741897609229)) (lf 63227623530515) (lf 16980599003)) (node (node (lf 14027071633) (lf 963886874261880876) (lf 14027071633) (lf 14027071633)) (node (lf 103366442500260) (lf 7674674288259443916838) (lf 103366442500260) (lf 103366442500260)) (lf 8389402717) (lf 3318163)) (node (node (lf 10537361555) (lf 12819136548) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 120958627840056) (lf 1564855) (lf 1564855)) (lf 1876069) (lf 3260747)) (node (node (lf 6509830169) (lf 14967079004) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 129756331606096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8389533805) (lf 89620398538776))) (node (node (node (lf 900803498022584452) (lf 109955994976296) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 96218744414351) (lf 91270471270436) (lf 96218744414351) (lf 96218744414351)) (lf 1744981) (lf 139105067180221)) (node (node (lf 1220629) (lf 1116988373153480750) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8560226090190170095654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1008927827197329564) (lf 3440925)) (node (node (lf 85837127663781805736280076) (lf 891817741928415288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276696404162) (lf 7674755365147364638780) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15369543845) (lf 3440987)) (node (node (lf 1351717) (lf 7453223273088327909388) (lf 1351717) (lf 1351717)) (lf 7315628101) (lf 7584194665) (lf 123156241842220)))) (node (node (node (node (lf 1138823) (lf 9150512881256066826256) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 7674692288364302270476) (lf 2751782949) (lf 2751782949)) (lf 5436465225) (lf 7986667575)) (node (node (lf 3020136461) (lf 113257214492712) (lf 3020136461) (lf 3020136461)) (node (lf 335889) (lf 8560118002699601379364) (lf 335889) (lf 335889)) (lf 12617996332616565440534) (lf 2023663)) (node (node (lf 5838675991) (lf 1564767) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 114360618450986) (lf 32439015923739) (lf 32439015923739)) (lf 1153045214564941984) (lf 3277107)) (node (node (lf 8117414155484147122316) (lf 945863686705791044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 114362363281476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500509225) (lf 3285391))) (node (node (node (lf 1155205) (lf 900803493190008856) (lf 1155205) (lf 1155205)) (node (lf 102816082649227) (lf 8117477196528920117260) (lf 102816082649227) (lf 102816082649227)) (lf 123709085573265) (lf 140754200477928)) (node (node (lf 11745239183) (lf 954858784151683116) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 114360215797796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 9224371956933029675162) (lf 1056865)) (node (node (lf 10268893333) (lf 882810540257738772) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 7674728341350577111096) (lf 8389107771) (lf 8389107771)) (lf 1876131) (lf 3547567)) (node (node (lf 1826971) (lf 1004423677142073424) (lf 1826971) (lf 1826971)) (node (lf 15638077641) (lf 114362765934666) (lf 15638077641) (lf 15638077641)) (lf 8255266859) (lf 3391869))) (node (node (node (lf 1630343) (lf 85769423519772) (lf 1630343) (lf 1630343)) (node (lf 59926403964941) (lf 8707691946493453205524) (lf 59926403964941) (lf 59926403964941)) (lf 102158438020456222074355730) (lf 16846250203)) (node (node (lf 5570207763) (lf 119854284357676) (lf 5570207763) (lf 5570207763)) (node (lf 103366442385556) (lf 828753598686363686) (lf 103366442385556) (lf 103366442385556)) (lf 6241820701) (lf 3293453)) (node (node (lf 12550627475) (lf 14966636582) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 8707908139066776682552) (lf 1597507) (lf 1597507)) (lf 7047258149) (lf 3490125)) (node (node (lf 15100813469) (lf 15839518828) (lf 15100813469) (lf 15100813469)) (node (lf 5436432397) (lf 1062963869054238800) (lf 5436432397) (lf 5436432397)) (lf 138554371817700) (lf 4496654376))) (node (node (node (lf 109961364504708) (lf 119852807585832) (lf 109961364504708) (lf 109961364504708)) (node (lf 1071961176664260774) (lf 6789167521225479897124) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 64327135158341) (lf 139104127525053)) (node (node (lf 10182981046450943836164) (lf 9297996782744185028662) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 129753513033766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1135030266232471708) (lf 3408159)) (node (node (lf 103914386186389) (lf 12819300408) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 909830486607085628) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7047274567) (lf 3375457)) (node (node (lf 10773348923200854310916) (lf 8707601870102859120652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12249124504285802479628) (lf 111225898279995991999184976) (lf 7516741676))))) (node (node (node (node (node (lf 155653) (lf 1135023667417153620) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 6936741460621285212172) (lf 56628540203047) (lf 56628540203047)) (lf 100949364644900102929465358) (lf 8255332403)) (node (node (lf 5033517067) (lf 900815587817930792) (lf 5033517067) (lf 5033517067)) (node (lf 3154485265) (lf 93469494558756) (lf 3154485265) (lf 3154485265)) (lf 64327672045589) (lf 1007735)) (node (node (lf 14295408787) (lf 8265069196502723313736) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136281) (lf 101166478721066) (lf 66524279136281) (lf 66524279136281)) (lf 1843423) (lf 3260709)) (node (node (lf 88521223348365) (lf 105015709433912) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 127555966140476) (lf 56630687899719) (lf 56630687899719)) (lf 15638257863) (lf 3514795))) (node (node (node (lf 1335435) (lf 1134986279256981520) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 7305793435686459179020) (lf 3825541157) (lf 3825541157)) (lf 62128917192783) (lf 16577781975)) (node (node (lf 702640716170477700) (lf 1117009263874179112) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 7305793448880598712356) (lf 32439284424723) (lf 32439284424723)) (lf 1108007568553853078) (lf 9445859000902036996286)) (node (node (lf 14429659287) (lf 846753702135431180) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 7231970451485188653106) (lf 103916399583387) (lf 103916399583387)) (lf 942181) (lf 3522871)) (node (node (lf 221199) (lf 13289119814) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 127556503011396) (lf 57729259987013) (lf 57729259987013)) (lf 136904835899593) (lf 3178869))) (node (node (node (lf 11074117765) (lf 783709905562746904) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 120955675049996) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123159329751184) (lf 140754200363192)) (node (node (lf 1187857) (lf 1116992771199516716) (lf 1187857) (lf 1187857)) (node (lf 12685041813) (lf 129753378816036) (lf 12685041813) (lf 12685041813)) (lf 68725987057755) (lf 3162371)) (node (node (lf 828750302635278484) (lf 1004417076045676564) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570745373) (lf 8707755016679445807160) (lf 68723570745373) (lf 68723570745373)) (lf 1990891) (lf 3342661)) (node (node (lf 1826959) (lf 990907379560972370) (lf 1826959) (lf 1826959)) (node (lf 58829979607051) (lf 127556905664586) (lf 58829979607051) (lf 58829979607051)) (lf 15906726059) (lf 3383707))) (node (node (node (lf 13356032135) (lf 9150404801462079504412) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 115458653700116) (lf 7315365933) (lf 7315365933)) (lf 133605361377491) (lf 68727329366109)) (node (node (lf 14161191059) (lf 7822239238048180518958) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968695318) (lf 8707709970787567370278) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 123709890977949) (lf 3375385)) (node (node (lf 1286173) (lf 12819185706) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 107764756545596) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3277139)) (node (node (lf 319523) (lf 129757338304620) (lf 319523) (lf 319523)) (node (lf 6241738765) (lf 129757942218856) (lf 6241738765) (lf 6241738765)) (lf 16913375460) (lf 7516741672)))) (node (node (node (node (lf 155659) (lf 783705503087001616) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 7453313345080875483148) (lf 100617059360903) (lf 100617059360903)) (lf 131405666967751) (lf 1126035163082014898)) (node (node (lf 13624254603) (lf 1008906378532012072) (lf 13624254603) (lf 13624254603)) (node (lf 925743) (lf 8707664933691781955620) (lf 925743) (lf 925743)) (lf 121510330671253) (lf 2105583)) (node (node (lf 117108257235077) (lf 1117005965339525198) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 103365502009386) (lf 12416639129) (lf 12416639129)) (lf 1843297) (lf 3211559)) (node (node (lf 121506572181645) (lf 1062954528037240892) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848834) (lf 7674737355146901635140) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16577781959) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 9297861658262689251352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8117450174931155845132) (lf 1400875) (lf 1400875)) (lf 7583965257) (lf 66528440393833)) (node (node (lf 85771571798148) (lf 119854284357672) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550856883) (lf 8560172045895129923620) (lf 12550856883) (lf 12550856883)) (lf 104576584825608357357961242) (lf 8658067553)) (node (node (lf 14429642887) (lf 14966423564) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 127555295051826) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 942147) (lf 3350935)) (node (node (lf 1319063) (lf 936859785985917002) (lf 1319063) (lf 1319063)) (node (lf 1477237857751474244) (lf 8707908145663846449220) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 1117020816129425608) (lf 3252619))) (node (node (node (lf 1105927) (lf 85764860084252) (lf 1105927) (lf 1105927)) (node (lf 3020251149) (lf 8707854071681992327180) (lf 3020251149) (lf 3020251149)) (lf 47834460741651) (lf 8255135803)) (node (node (lf 10805715085) (lf 109958679560236) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 6936741474914936373286) (lf 12416491669) (lf 12416491669)) (lf 6510321749) (lf 3260675)) (node (node (lf 3959660571) (lf 1062972117538930708) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 8560226100085774745656) (lf 16980091037) (lf 16980091037)) (lf 1990819) (lf 3457353)) (node (node (lf 270365) (lf 1062972121699680338) (lf 270365) (lf 270365)) (node (lf 981897982089117834) (lf 115462680232016) (lf 981897982089117834) (lf 981897982089117834)) (lf 15772246187) (lf 89619861700624))) (node (node (node (lf 13490069637) (lf 95660598984744) (lf 13490069637) (lf 13490069637)) (node (lf 59926403915789) (lf 6789149506826970382372) (lf 59926403915789) (lf 59926403915789)) (lf 8929188018558074372242) (lf 114852675792889672121417788)) (node (node (lf 14161240211) (lf 954858786031042606) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 882796794214907942) (lf 135802102669479) (lf 135802102669479)) (lf 139103322218653) (lf 3522841)) (node (node (lf 51129237020685) (lf 860290895269298232) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 882808888842813500) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3424599)) (node (node (lf 1368227) (lf 6789140486433576091660) (lf 1368227) (lf 1368227)) (lf 5436383245) (lf 16040714415) (lf 109962102112300)))) (node (node (node (node (lf 1204357) (lf 783705507516235792) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 8707691942095406694412) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8781650092566125265038) (lf 13724936103172250566740)) (node (node (lf 13624500363) (lf 954873077803057192) (lf 13624500363) (lf 13624500363)) (node (lf 368657) (lf 7453313358275015016484) (lf 368657) (lf 368657)) (lf 117112082825364) (lf 2056431)) (node (node (lf 1677910035) (lf 9150593986731289870426) (lf 1677910035) (lf 1677910035)) (node (lf 136351858475160) (lf 107763548586026) (lf 136351858475160) (lf 136351858475160)) (lf 141302345474257) (lf 3211569)) (node (node (lf 8117288054694580748428) (lf 909834889686761540) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023060679) (lf 111063828348996) (lf 127008023060679) (lf 127008023060679)) (lf 66528037642313) (lf 3342697))) (node (node (node (lf 2483200005) (lf 83570400231448) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 8560181039900245147660) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 62128917192777) (lf 13872528070710259417144)) (node (node (lf 5301985295) (lf 138546787516456) (lf 5301985295) (lf 5301985295)) (node (lf 16308986035) (lf 8707755005684329529380) (lf 16308986035) (lf 16308986035)) (lf 121510733373595) (lf 1056889)) (node (node (lf 1261038683667218452) (lf 860285395295158292) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548349) (lf 8707709980683172020280) (lf 1548349) (lf 1548349)) (lf 1925349) (lf 3473729)) (node (node (lf 1269911) (lf 945870283775557712) (lf 1269911) (lf 1269911)) (node (lf 15638012103) (lf 120959567364166) (lf 15638012103) (lf 15638012103)) (lf 7315742795) (lf 3506553))) (node (node (node (lf 1171591) (lf 85769423487004) (lf 1171591) (lf 1171591)) (node (lf 59926403964965) (lf 91269397528596) (lf 59926403964965) (lf 59926403964965)) (lf 50033618214931) (lf 16980598971)) (node (node (lf 936836693155233932) (lf 1008922871206674476) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103366442500244) (lf 101166210285606) (lf 103366442500244) (lf 103366442500244)) (lf 6510321693) (lf 3326211)) (node (node (lf 10537361547) (lf 14966620196) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 127555697705016) (lf 1564847) (lf 1564847)) (lf 7315726437) (lf 3293515)) (node (node (lf 794657) (lf 15570821224) (lf 794657) (lf 794657)) (node (lf 5436432453) (lf 13959594064) (lf 5436432453) (lf 5436432453)) (lf 7584194605) (lf 954870333855924252))) (node (node (node (lf 109960827551876) (lf 113254932512808) (lf 109960827551876) (lf 109960827551876)) (node (lf 131403384971431) (lf 8560036937906308562980) (lf 131403384971431) (lf 131403384971431)) (lf 51132995625029) (lf 141304224653533)) (node (node (lf 46731190542357) (lf 1135002771931398190) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 8707800042780114944038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9298167940976811344028) (lf 3490077)) (node (node (lf 85837127663780156267462668) (lf 909832140437930040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 954873085387358340) (lf 111063291478076) (lf 954873085387358340) (lf 954873085387358340)) (lf 1062977070777794724) (lf 3490139)) (node (node (lf 10773348923201055662114) (lf 7674584201973245181964) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 6241689613) (lf 7584194641) (lf 123158389325868)))) (node (node (node (node (lf 1204359) (lf 954842293356625936) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 103363488743436) (lf 31338833174565) (lf 31338833174565)) (lf 6510223439) (lf 16712130803)) (node (node (lf 80999653353768227677749252) (lf 963886874261880872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 925737) (lf 8707691955289546227748) (lf 925737) (lf 925737)) (lf 12618104422856248672278) (lf 2023647)) (node (node (lf 5838921751) (lf 860268902083624972) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 8707800044979138199594) (lf 67623924949035) (lf 67623924949035)) (lf 9445746397716005126304) (lf 3309875)) (node (node (lf 8117414157133615890572) (lf 13154902084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 8560226106682844512324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 108807751488355205487820840) (lf 3441009))) (node (node (node (lf 1220741) (lf 1008889885857513496) (lf 1220741) (lf 1220741)) (node (lf 129204361715851) (lf 8707773006888699510796) (lf 129204361715851) (lf 129204361715851)) (lf 123709085524113) (lf 1153058410315186360)) (node (node (lf 13892722831) (lf 95665028186156) (lf 13892722831) (lf 13892722831)) (node (lf 12685090995) (lf 8560226089090658467876) (lf 12685090995) (lf 12685090995)) (lf 9224371956933029609626) (lf 17249050873)) (node (node (lf 12416393367) (lf 891817739512496148) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 107764488110136) (lf 68723570860061) (lf 68723570860061)) (lf 1925351) (lf 3178821)) (node (node (lf 1237135) (lf 1062972121565462608) (lf 1237135) (lf 1237135)) (node (lf 1044949476249747652) (lf 8560226109981379395658) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7181262891) (lf 3416479))) (node (node (node (lf 11208351879) (lf 1116978477548273692) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 8707709960891962720276) (lf 4094009381) (lf 4094009381)) (lf 120410953392339) (lf 16846119099)) (node (node (lf 5570453523) (lf 123152819290156) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 7231970444888118886438) (lf 1499191) (lf 1499191)) (lf 68725718556701) (lf 3178773)) (node (node (lf 14698111123) (lf 860285396771553322) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 1044936276405190712) (lf 565315) (lf 565315)) (lf 7852630117) (lf 3359055)) (node (node (lf 10805780625) (lf 1564788) (lf 10805780625) (lf 10805780625)) (node (lf 6241738821) (lf 127557442535506) (lf 6241738821) (lf 6241738821)) (lf 138554371817700) (lf 13086588968))) (node (node (node (lf 1138699) (lf 123151745122344) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 6936741473815424745508) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 46734814781461) (lf 1153060609606910172)) (node (node (lf 10182981046451145187332) (lf 954863184077553718) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515577) (lf 11141021734) (lf 1515577) (lf 1515577)) (lf 794719) (lf 3522847)) (node (node (lf 121506572230805) (lf 12348809272) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 114361826410556) (lf 1630279) (lf 1630279)) (lf 7047274535) (lf 3408225)) (node (node (lf 125355399856260) (lf 738667312487628812) (lf 125355399856260) (lf 125355399856260)) (lf 12249124504285802430476) (lf 1990771) (lf 13087146028))))) (node (node (node (node (node (lf 286725) (lf 123156241973344) (lf 286725) (lf 286725)) (node (lf 56628540137479) (lf 8707628891700623392780) (lf 56628540137479) (lf 56628540137479)) (lf 100949364644900102929432590) (lf 7718199347)) (node (node (lf 9597722763) (lf 954858784151683112) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 8560054952304818077732) (lf 7583686701) (lf 7583686701)) (lf 64327135043605) (lf 14093889000144529899614)) (node (node (lf 86321931657349) (lf 954873079682203720) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825541145) (lf 8707691958588081111082) (lf 3825541145) (lf 3825541145)) (lf 1827035) (lf 3309861)) (node (node (lf 121506840682645) (lf 882810542942093372) (lf 121506840682645) (lf 121506840682645)) (node (lf 47833655336967) (lf 129754989428796) (lf 47833655336967) (lf 47833655336967)) (lf 15638257831) (lf 3539297))) (node (node (node (lf 1597579) (lf 702645107706527768) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 7453367388276404027404) (lf 7046766629) (lf 7046766629)) (lf 53331750412305) (lf 16577781943)) (node (node (lf 79174300680324) (lf 1135023662652096552) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357227327522) (lf 7453367401470543560740) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 9076798001593970114710) (lf 2105473)) (node (node (lf 12282159251) (lf 882810539720867852) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 8707709977384637136946) (lf 138001394393259) (lf 138001394393259)) (lf 876647) (lf 3359035)) (node (node (lf 188431) (lf 14966898758) (lf 188431) (lf 188431)) (node (lf 57729796874311) (lf 129755526299716) (lf 57729796874311) (lf 57729796874311)) (lf 1117020816129425608) (lf 3277173))) (node (node (node (lf 13221601413) (lf 819738702581776408) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 127552744914956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 123159329702032) (lf 8389615731)) (node (node (lf 5435957261) (lf 954865381221548076) (lf 5435957261) (lf 5435957261)) (node (lf 12013838485) (lf 11006804004) (lf 12013838485) (lf 12013838485)) (lf 53332555816989) (lf 3187075)) (node (node (lf 1269787) (lf 12819005460) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 111063023042616) (lf 12685107357) (lf 12685107357)) (lf 1925315) (lf 3162439)) (node (node (lf 8191210140627507527822) (lf 1004423677276291154) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 129755928952906) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040943819) (lf 3441023))) (node (node (node (lf 10268844167) (lf 9150422815860589019164) (lf 10268844167) (lf 10268844167)) (node (lf 7315234829) (lf 127553281785876) (lf 7315234829) (lf 7315234829)) (lf 133605092909203) (lf 68727329366077)) (node (node (lf 12013723795) (lf 837765195719196718) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968597014) (lf 107763280150566) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 121510733455517) (lf 3408153)) (node (node (lf 15944730714125) (lf 105014769909802) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 8117450201319434911804) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3342675)) (node (node (lf 352291) (lf 6936642381429482881036) (lf 352291) (lf 352291)) (node (lf 7315480589) (lf 15570206824) (lf 7315480589) (lf 7315480589)) (lf 1957999) (lf 13087146024)))) (node (node (node (node (lf 77978150488493595035746308) (lf 79172353720336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 7674674273965792755724) (lf 127005875364007) (lf 127005875364007)) (lf 8781650092566125297862) (lf 68727597867093)) (node (node (lf 11476787339) (lf 100063074762792) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 6936804524210208047140) (lf 7583686673) (lf 7583686673)) (lf 120960574963908) (lf 2105567)) (node (node (lf 14295441557) (lf 1008922872280514644) (lf 14295441557) (lf 14295441557)) (node (lf 16711622839) (lf 8560136020396645777450) (lf 16711622839) (lf 16711622839)) (lf 12987084341976450695200) (lf 3162411)) (node (node (lf 121508719730837) (lf 1062952873400983612) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821732469624815622) (lf 108864805060676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781927) (lf 3178857))) (node (node (node (lf 1409392645) (lf 83565836828696) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 8560172032700990390284) (lf 32438747504683) (lf 32438747504683)) (lf 5436416017) (lf 70926621122665)) (node (node (lf 5301723147) (lf 123152819290152) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 8707745998485074772004) (lf 12282388627) (lf 12282388627)) (lf 104576584825608357357895706) (lf 1056893)) (node (node (lf 14429905047) (lf 105012756643852) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 8707908135768241799218) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 942115) (lf 3375425)) (node (node (lf 1319055) (lf 13557555274) (lf 1319055) (lf 1319055)) (node (lf 114912455614661) (lf 1044942873474957380) (lf 114912455614661) (lf 114912455614661)) (lf 136355080093896) (lf 3375481))) (node (node (node (lf 2617368583) (lf 963856087935942684) (lf 2617368583) (lf 2617368583)) (node (lf 7315234859) (lf 8707908114877520871436) (lf 7315234859) (lf 7315234859)) (lf 63228026200147) (lf 16980599027)) (node (node (lf 14026940557) (lf 1117002666804314156) (lf 14026940557) (lf 14026940557)) (node (lf 12684927125) (lf 6936804525309719674918) (lf 12684927125) (lf 12684927125)) (lf 68725987057749) (lf 3285391)) (node (node (lf 6107144219) (lf 105013293514772) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 8707800052675719594040) (lf 138551150198940) (lf 138551150198940)) (lf 1597603) (lf 3490121)) (node (node (lf 6509830173) (lf 115461539659858) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 120960238452816) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1941613) (lf 107212047745040))) (node (node (node (lf 13490135185) (lf 100059182366760) (lf 13490135185) (lf 13490135185)) (node (lf 1433647) (lf 6936723459416915230756) (lf 1433647) (lf 1433647)) (lf 8929206032956583854226) (lf 114852675792886373586534460)) (node (node (lf 14161436819) (lf 981880383795314734) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 8707773021182350671910) (lf 100617327796375) (lf 100617327796375)) (lf 139103053717661) (lf 3375389)) (node (node (lf 51131384569877) (lf 846777891391242296) (lf 51131384569877) (lf 51131384569877)) (node (lf 5704851525) (lf 108864268189756) (lf 5704851525) (lf 5704851525)) (lf 15906676933) (lf 3359067)) (node (node (lf 1400995) (lf 6936714439023520940044) (lf 1400995) (lf 1400995)) (lf 6241787917) (lf 1076488969238724782) (lf 109964249595948)))) (node (node (node (node (lf 1335429) (lf 900799097828081680) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 7231970430594467725324) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8781650092016033906830) (lf 8121147479)) (node (node (lf 1155085) (lf 109958679560232) (lf 1155085) (lf 1155085)) (node (lf 925741) (lf 7674674287159932289060) (lf 925741) (lf 925741)) (lf 120960574849172) (lf 2056415)) (node (node (lf 1677910023) (lf 1117015860944175200) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 8560172049193664806954) (lf 1531963) (lf 1531963)) (lf 123709890896033) (lf 3244337)) (node (node (lf 8117414157133615939732) (lf 936856487451033668) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489772093634) (lf 8560199085085080240196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66528037642281) (lf 3195245))) (node (node (node (lf 4630683653) (lf 1116976278524985368) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 7674755338759085572108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 62128917192721) (lf 136905775456441)) (node (node (lf 9731956875) (lf 819750793317302316) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 111061680865316) (lf 102816619585683) (lf 102816619585683)) (lf 9224371956933029675210) (lf 8657969249)) (node (node (lf 1261038684137005078) (lf 860288693830090772) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4094124077) (lf 846777892800528440) (lf 4094124077) (lf 4094124077)) (lf 1990885) (lf 3506497)) (node (node (lf 1269903) (lf 13960208464) (lf 1269903) (lf 1269903)) (node (lf 14027399365) (lf 127556637229126) (lf 14027399365) (lf 14027399365)) (lf 7315742763) (lf 3187075))) (node (node (node (lf 1237127) (lf 837755296490553372) (lf 1237127) (lf 1237127)) (node (lf 33538124898317) (lf 101165002326036) (lf 33538124898317) (lf 33538124898317)) (lf 102158438002440724053245970) (lf 16846315739)) (node (node (lf 1204243) (lf 116555749425196) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 8560118003799113007142) (lf 101167016476820) (lf 101167016476820)) (lf 68725987057693) (lf 3416479)) (node (node (lf 12550643867) (lf 105014367256612) (lf 12550643867) (lf 12550643867)) (node (lf 499769) (lf 129754720993336) (lf 499769) (lf 499769)) (lf 7852597349) (lf 3342667)) (node (node (lf 10805813401) (lf 15571083368) (lf 10805813401) (lf 10805813401)) (node (lf 6241787979) (lf 8707908152260916215888) (lf 6241787979) (lf 6241787979)) (lf 8389500973) (lf 1008913529384468508))) (node (node (node (lf 109961364422788) (lf 116553870049320) (lf 109961364422788) (lf 109961364422788)) (node (lf 131403384938639) (lf 8707610890496253411364) (lf 131403384938639) (lf 131403384938639)) (lf 64327672045651) (lf 141304224653501)) (node (node (lf 10182981046451145187346) (lf 7822257256844736544822) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653869361651925142) (lf 936839989743452198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1135030266232520860) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 936853738202202168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 8117477222917199183932) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1892455) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 90169349013516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7315431437) (lf 8657969257) (lf 7516553251)))) (node (node (node (node (lf 1335431) (lf 981863891120898064) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 8560136003903971360780) (lf 57727112241189) (lf 57727112241189)) (lf 7583965263) (lf 16712130743)) (node (node (lf 86321394720907) (lf 981901273039798312) (lf 86321394720907) (lf 86321394720907)) (node (lf 925713) (lf 828752499174735908) (lf 925713) (lf 925713)) (lf 12618104422856248573974) (lf 2023615)) (node (node (lf 10268893331) (lf 860285394758287372) (lf 10268893331) (lf 10268893331)) (node (lf 11585104750433446281242) (lf 129753781469226) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1153045214564843680) (lf 3326259)) (node (node (lf 270363) (lf 14966882372) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 8707800059272789360708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 108807456308923179341512744) (lf 3457393))) (node (node (node (lf 1351813) (lf 83570400264216) (lf 1351813) (lf 1351813)) (node (lf 837765199679471754) (lf 114358605185036) (lf 837765199679471754) (lf 837765199679471754)) (lf 123159329751240) (lf 140754200477880)) (node (node (lf 11745222795) (lf 1135002771930857516) (lf 11745222795) (lf 11745222795)) (node (lf 12416606373) (lf 8707800041680603316260) (lf 12416606373) (lf 12416606373)) (lf 9224371956382669815962) (lf 17249050849)) (node (node (lf 10805780629) (lf 1004411578487455764) (lf 10805780629) (lf 10805780629)) (node (lf 4094009373) (lf 8560172056890246201400) (lf 4094009373) (lf 4094009373)) (lf 1990887) (lf 3195205)) (node (node (lf 1564823) (lf 114362028032080) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 8707800062571324244042) (lf 6107553867) (lf 6107553867)) (lf 16040960235) (lf 3506557))) (node (node (node (lf 13355835527) (lf 783712104586002460) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 107762072190996) (lf 3020201997) (lf 3020201997)) (lf 133605092925651) (lf 2072701)) (node (node (lf 10134659219) (lf 1135030259721961516) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 7453331373773036159014) (lf 31339772796967) (lf 31339772796967)) (lf 8389369885) (lf 3277077)) (node (node (lf 12550627467) (lf 860288695306485802) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 7305793462074738245692) (lf 581699) (lf 581699)) (lf 7315693637) (lf 3457359)) (node (node (lf 15100813465) (lf 1826932) (lf 15100813465) (lf 15100813465)) (node (lf 7315480645) (lf 14093811794) (lf 7315480645) (lf 7315480645)) (lf 15906717924) (lf 100066497314856))) (node (node (node (lf 2885787659) (lf 7516553256) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 7231889378995314442276) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 64327135158293) (lf 1153060609606910140)) (node (node (lf 86321931657363) (lf 9150539923744552026166) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655849) (lf 8707908129171172032550) (lf 3825655849) (lf 3825655849)) (lf 778331) (lf 3178789)) (node (node (lf 103914386186381) (lf 14966784056) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 8117504244514963456060) (lf 47834058006599) (lf 47834058006599)) (lf 7986798631) (lf 3440993)) (node (node (lf 1368103) (lf 6936723446222775697420) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 7852679251) (lf 95668451278894))))) (node (node (node (node (node (lf 90119) (lf 702640714223419408) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 6936777489418304241676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912858300615) (lf 16846315731)) (node (node (lf 10403029131) (lf 95665028186152) (lf 10403029131) (lf 10403029131)) (node (lf 385065) (lf 8707628904894762926116) (lf 385065) (lf 385065)) (lf 121510330785989) (lf 2105595)) (node (node (lf 10537345173) (lf 1008916275210747976) (lf 10537345173) (lf 10537345173)) (node (lf 8120639529) (lf 7231970447087142141994) (lf 8120639529) (lf 8120639529)) (lf 1827031) (lf 3326245)) (node (node (lf 103914654638221) (lf 945860937725395004) (lf 103914654638221) (lf 103914654638221)) (node (lf 56629748359175) (lf 8707908141265799938108) (lf 56629748359175) (lf 56629748359175)) (lf 16040911047) (lf 3162467))) (node (node (node (lf 1335443) (lf 6715317487938654404632) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 7674728317161321299980) (lf 57728185999397) (lf 57728185999397)) (lf 62127843434513) (lf 16577650871)) (node (node (lf 85771571798154) (lf 117655261069352) (lf 85771571798154) (lf 85771571798154)) (node (lf 11289920813158002606098) (lf 7674728330355460833316) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1794139) (lf 8658067577)) (node (node (lf 14429642899) (lf 945860934504169484) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 107764085456946) (lf 102816351084699) (lf 102816351084699)) (lf 942183) (lf 3440955)) (node (node (lf 10551960966120767406094) (lf 1004423676470984774) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 57729796874309) (lf 13154287684) (lf 57729796874309) (lf 57729796874309)) (lf 136355080093924) (lf 3309941))) (node (node (node (lf 13221666949) (lf 9150404799263056248856) (lf 13221666949) (lf 13221666949)) (node (lf 3020251173) (lf 129751768203276) (lf 3020251173) (lf 3020251173)) (lf 1728595) (lf 8389615707)) (node (node (lf 9731956877) (lf 102262098051116) (lf 9731956877) (lf 9731956877)) (node (lf 12685090981) (lf 8707908128071660404772) (lf 12685090981) (lf 12685090981)) (lf 6241869853) (lf 3219847)) (node (node (lf 1946378259) (lf 14966489108) (lf 1946378259) (lf 1946378259)) (node (lf 16980091067) (lf 8707773031077955321912) (lf 16980091067) (lf 16980091067)) (lf 1925283) (lf 3375433)) (node (node (lf 1318945) (lf 1044950575089516626) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 13556940874) (lf 129207314800843) (lf 129207314800843)) (lf 16040943787) (lf 3506559))) (node (node (node (lf 13490069639) (lf 9150539909450900865052) (lf 13490069639) (lf 13490069639)) (node (lf 33538124849165) (lf 9933062164) (lf 33538124849165) (lf 33538124849165)) (lf 8929206034056162730178) (lf 68727329235005)) (node (node (lf 14161207443) (lf 9297996778346138517550) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8560172046994641551398) (lf 101717107957927) (lf 101717107957927)) (lf 139103322218709) (lf 3424537)) (node (node (lf 18143888187405) (lf 12819251250) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 8560172059089269456956) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3359063)) (node (node (lf 417827) (lf 6125057699778824273932) (lf 417827) (lf 417827)) (node (lf 6241787973) (lf 15838642284) (lf 6241787973) (lf 6241787973)) (lf 16040943791) (lf 95668450738220)))) (node (node (node (node (lf 1106053) (lf 783705503087034384) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 101164465455116) (lf 819750800901554310) (lf 819750800901554310)) (lf 8191291231262545068174) (lf 13724918087124272316500)) (node (node (lf 11476885643) (lf 1116992771199516712) (lf 11476885643) (lf 11476885643)) (node (lf 368681) (lf 7231952429390097743908) (lf 368681) (lf 368681)) (lf 990909030104334484) (lf 2105535)) (node (node (lf 7822122132367603810436) (lf 1117009263874408532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136901614297241) (lf 8707709972986590625834) (lf 136901614297241) (lf 136901614297241)) (lf 106390194929471084095471648) (lf 3195179)) (node (node (lf 121508719730829) (lf 105015977869372) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821735768159698950) (lf 8560181070686570725444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15503777959) (lf 3211625))) (node (node (node (lf 2483134469) (lf 819738698689347608) (lf 2483134469) (lf 2483134469)) (node (lf 32438747488267) (lf 8707745985290935238668) (lf 32438747488267) (lf 32438747488267)) (lf 7584096337) (lf 66528306077753)) (node (node (lf 3154239495) (lf 1135030259721961512) (lf 3154239495) (lf 3154239495)) (node (lf 16308953267) (lf 108862657576996) (lf 16308953267) (lf 16308953267)) (lf 121510733439179) (lf 8658034801)) (node (node (lf 1253401) (lf 1004393986301149204) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 103366441533496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 106994141370981130044981282) (lf 3408193)) (node (node (lf 1564833) (lf 14966931530) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 111063962566726) (lf 13490512069) (lf 13490512069)) (lf 136355080077512) (lf 3424633))) (node (node (node (lf 4764852231) (lf 981870486713860124) (lf 4764852231) (lf 4764852231)) (node (lf 33538124898341) (lf 90169885884436) (lf 33538124898341) (lf 33538124898341)) (lf 50033483997203) (lf 16980599019)) (node (node (lf 114909770817677) (lf 113257214492716) (lf 114909770817677) (lf 114909770817677)) (node (lf 846777896962130068) (lf 7231952430489609371686) (lf 846777896962130068) (lf 846777896962130068)) (lf 53332555767837) (lf 3293443)) (node (node (lf 6107389979) (lf 882810541331480612) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 115461069619256) (lf 1564859) (lf 1564859)) (lf 8929278100447367282850) (lf 3162443)) (node (node (lf 270361) (lf 14765514844) (lf 270361) (lf 270361)) (node (lf 1053962173196812426) (lf 127557308317776) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8389501035) (lf 89619862257680))) (node (node (node (lf 83572548485252) (lf 102258474057768) (lf 83572548485252) (lf 83572548485252)) (node (lf 3154468903) (lf 7674593222366639472676) (lf 3154468903) (lf 3154468903)) (lf 8929206034056095482002) (lf 139105067180253)) (node (node (lf 7748434236364146507923) (lf 1008901981559586862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 114360350015526) (lf 135801968418983) (lf 135801968418983)) (lf 1135030266232520916) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 882810542673657912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115941660810297348) (lf 8707755018878469062716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676901) (lf 3391835)) (node (node (lf 1466531) (lf 7231862344203410636812) (lf 1466531) (lf 1466531)) (lf 7315529741) (lf 62129722695761) (lf 113262784528428)))) (node (node (node (node (lf 1597573) (lf 8265069165716397735952) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 7305757406889440149516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1712209) (lf 8121147447)) (node (node (lf 1946263563) (lf 1008919572671741992) (lf 1946263563) (lf 1946263563)) (node (lf 7583670289) (lf 101166076067876) (lf 7583670289) (lf 7583670289)) (lf 1761367) (lf 2056383)) (node (node (lf 3691192343) (lf 1135043453861691504) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 882798993238163498) (lf 33539064487979) (lf 33539064487979)) (lf 1013431976714698912) (lf 3162419)) (node (node (lf 8117414157133615939724) (lf 1004417079266902084) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 8707773037675025088580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129453998121) (lf 3244397))) (node (node (node (lf 4630814725) (lf 819738698689380376) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 111060070252556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 114912858284177) (lf 141303956185273)) (node (node (lf 9731956871) (lf 837765192095219756) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 8707773020082839044132) (lf 133603213631667) (lf 133603213631667)) (lf 8191345281055680184474) (lf 1056881)) (node (node (lf 1261038684137005076) (lf 860290892853379092) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4094124061) (lf 7453367412465659838520) (lf 4094124061) (lf 4094124061)) (lf 1876163) (lf 3522881)) (node (node (lf 1564827) (lf 14966980688) (lf 1564827) (lf 1564827)) (node (lf 15638012101) (lf 129755660517446) (lf 15638012101) (lf 15638012101)) (lf 7449960491) (lf 3219847))) (node (node (node (lf 1368199) (lf 1008892084880769052) (lf 1368199) (lf 1368199)) (node (lf 59927477723179) (lf 8560117993903508357140) (lf 59927477723179) (lf 59927477723179)) (lf 102158438020455122562727954) (lf 16846315707)) (node (node (lf 3422724115) (lf 117655261069356) (lf 3422724115) (lf 3422724115)) (node (lf 103366039732372) (lf 8707691956389057855526) (lf 103366039732372) (lf 103366039732372)) (lf 8389369941) (lf 3244301)) (node (node (lf 14698127515) (lf 12819152934) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253529727008) (lf 12348981304) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 7047258181) (lf 3391821)) (node (node (lf 10805813393) (lf 15839256684) (lf 10805813393) (lf 10805813393)) (node (lf 7315529803) (lf 1044949470544724048) (lf 7315529803) (lf 7315529803)) (lf 110016824881924623630630956) (lf 10939105320))) (node (node (node (lf 109961364504710) (lf 117653515894824) (lf 109961364504710) (lf 109961364504710)) (node (lf 855780147877691534) (lf 747687705881919524) (lf 855780147877691534) (lf 855780147877691534)) (lf 51132995624981) (lf 141304224522429)) (node (node (lf 10182981044251920580612) (lf 837769593765707830) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 127554489745446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1135028616763703452) (lf 3359007)) (node (node (lf 86322065875085) (lf 945860937456959544) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 8560199080687033729084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986815079) (lf 3318163)) (node (node (lf 10773348921001831055364) (lf 8560027917512914272268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 7315628045) (lf 7584161873) (lf 10939662380)))) (node (node (node (node (lf 1597575) (lf 9150593946049359642640) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 8707709956493916209164) (lf 3825541159) (lf 3825541159)) (lf 53331750412361) (lf 16577880279)) (node (node (lf 86321394720901) (lf 1008922871206674472) (lf 86321394720901) (lf 86321394720901)) (node (lf 11216124825265393434640) (lf 103365099356196) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 1108007568553951430) (lf 1958111)) (node (node (lf 10268893319) (lf 860288693293219852) (lf 10268893319) (lf 10268893319)) (node (lf 11585104750433446215706) (lf 101167015591986) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 843877) (lf 3359031)) (node (node (lf 270359) (lf 1062957277017636932) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 115461874925636) (lf 1646665) (lf 1646665)) (lf 108807751456828358694338600) (lf 3482023))) (node (node (node (lf 1613957) (lf 1116976278525018136) (lf 1613957) (lf 1613957)) (node (lf 1053944579064422562) (lf 8560226075896518934540) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1008921229322158224) (lf 136905708339384)) (node (node (lf 11745222791) (lf 954863182198259756) (lf 11745222791) (lf 11745222791)) (node (lf 12416606357) (lf 120957285662756) (lf 12416606357) (lf 12416606357)) (lf 1810525) (lf 17249018081)) (node (node (lf 12416393365) (lf 909832138022010900) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 8707746009480191049784) (lf 8389107757) (lf 8389107757)) (lf 1892547) (lf 3260741)) (node (node (lf 1826967) (lf 14094426194) (lf 1826967) (lf 1826967)) (node (lf 7181295691) (lf 115462277578826) (lf 7181295691) (lf 7181295691)) (lf 16846266603) (lf 3539325))) (node (node (node (lf 11208417415) (lf 6863008536317934354460) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 114359142055956) (lf 7315234853) (lf 7315234853)) (lf 118211795902611) (lf 68727732084845)) (node (node (lf 10403094675) (lf 136347495825452) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 7674692302657953431590) (lf 65424633258023) (lf 65424633258023)) (lf 123709890978005) (lf 3293461)) (node (node (lf 14698111115) (lf 860290894329774122) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 7453367414664683094076) (lf 614467) (lf 614467)) (lf 7315693605) (lf 3490127)) (node (node (lf 15100813457) (lf 127556167565416) (lf 15100813457) (lf 15100813457)) (node (lf 5033730061) (lf 127558113624156) (lf 5033730061) (lf 5033730061)) (lf 16913375466) (lf 109962102112296))) (node (node (node (lf 5033271307) (lf 136347495268392) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 7305676355290286866468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 64327672045637) (lf 1153060609606779068)) (node (node (lf 10268876947) (lf 1008906379606097974) (lf 10268876947) (lf 10268876947)) (node (lf 3825655833) (lf 6936804527508742930474) (lf 3825655833) (lf 3825655833)) (lf 778327) (lf 3195173)) (node (node (lf 121506572230797) (lf 1044940129259290680) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 8560226102284798001212) (lf 56630151028807) (lf 56630151028807)) (lf 6912794663) (lf 3473761)) (node (node (lf 30239724216359) (lf 8707610877302113878028) (lf 30239724216359) (lf 30239724216359)) (lf 44535523139655) (lf 7852679219) (lf 981901280086278228))))))
set_option maxRecDepth 524288 in
private def p20514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc121831505520ac458f40a1800214e429b8b5704122a5c3648b3b007e00ac06a856d16aa07842a8853312f225f40708b1f0bfe308405086fd0dfe1b1436387170e260aa418a817718662c0c12284f715a609c409e80dd141e032c0c180a289ef14cc5ab800104122a5c29c85370d922cec01f802b01c22c7c06a81e10bfe15442b68b551842028437e86c50e2e0aa418a8c331606091413680e3169e13dc38484710af6081c0288c2e827b09b401f897912fa09c406e85f1027a0a7c06180c500e20ed45a44c3384122a5c0f08b57000214e429b86c9167600fc01580e1163e17fc06a85510ada2d5461080a10dfa1b140718b4f09ee1e1c23883610b6a14bc2bc8c2f96820ebc1b941778a7214cc1298176814307844bc897d180a283c0f9826901422cba610c209182f089454b4c0583c200bc60b44f786c21bf438186c50d9a1d843d284570c223094253865d0cc62cbc5a8848b031a13da364cb570a6e14cc61086fd0d8a1d8436480390076283c52a83df07e612145a28b51180a0f3a364cc210e0a1b443a087030d9a1b741048a97006e0d6c0008b570aa214e429b8531005603543648a55090a0dbc07b839f074e0e8c0978b49168201c41cc80cd080e309e50783df16891b2606a87050da21d0437e86c50ec20d6c5ab855101c2038c58f8b4f0bfe11e422a836f092e1b22610c209152e00dc0f0855118412fd60b180f88f6f078412781f8841315bc5aa85711676082461546c98a6e14c41cf83a307362d02104c03d0ade2d542b8820916750e360ea814284130fa46174187819a2d220bbc243160502860c3818901ba031c0504001871a00145aa8001165e05dc2b88b3b006a0b3452a4177871a00145aa8001165e14e4299897912fa2a5c0178a0f02ee2c0c618824282ef0e3454b805715a608740028b5503c601645a08579009609bc3db8bf4800b15bc2b68a97006e2cea000c05715a608842a88b570096015c5698059168215e400d838d02ee2c0c1048a970ae22cec0188a0f0746003c00086c50f1a16742f78c2e8003095c2da800103c614e429a80048413095c2da800103c62d5c2a885390a6a08740f986fd0d8a0016384870d0e2e082411b800505b60c5415c8b1e82ef0e3402b8ad303c615440bb8a97043a00dc59d856d16aa309c13481f282ef0e3402b8ad300b22d0402a8053001e2d5c29c853312f225f42b8856f16762d541d18031006a283c52a824104da1b24050817703060712364c0c304421b22618c05500a6003c0c38745864607121c6c38d00ae2b4c6148b3b0e8a2a5c2b78b55001e0fd41f48a0f185f2d24616c0cd01491e5e3d5879698570fd45074187830e032c050474580ae2b4c0f185510e8930a60f185510ae22a5c3a2c21d03ed0e3602c8b410096006c1c68b3b0e8a15c454b4745809601645a086fd0d8a1c2402b8ad303c615e410e8207184e09bc581438d8e0a1b443a086fd0d8a1d142bc835d16ae154429b853507460e341b7849708e211e42358b4e984f14cc29c8059168215e402b8ad30dfa1b14384804b03c60874103826d0481309633286109847097c5aa4c21844a07da60fc22503e930761ee83f518372d140458a0e9833033405147638ec6120c23e8b51095e2d3a3b1c7630f4a3014308866316a1305e13581f8982b189c09682f498272d3c257846c98232d042038398981f15c454b802f03f125ee129826b1606022450746d58ada2d5436a83e5141d1b562b88a970daa29544bc897d010e303236ac56d16aa16cc1af8b570aa201ec00881e106c600cc6078a0f01122c0c1b9825308e2302437e87030d8a1b34361870d0dba1e9411b83e116a2121c4bd8b4f029617f406c86110cca1b52607c56d07ca2d52606c0190022021406680710dcb04f409c81c48dab03e407b800d039204540b886ef0daa1b9409a4c0b88fa036407c4c098ac607e2603c627025a1282602c4a7095e2d3c1b085fd01b2115a4bdc1e108e2121c5a780d903f21be607c816b8e0605963cc86dc815f00bc0f0847112f605ac0b3816516a2121c5ab8b4f06c217f406c81f90dfa1c0c36286cd0d861c343b086dd0f4a003411a845701ee184408a80af0c8e12b40d3876f0f761be258bc1190c2a1ece09a86330dd21e0c3d94079835a06ac13e869905ed01de03c800f00ed1476281851c8f230d9c3c847958b0a0ba402f82148f23172c04983cc8d9317c42a982630cca0a7c38987150d8e1b243ca87910bae14942ce4b01960218bc58b40dd81be03740e24bf5849a2fd2601c5690ada2b1a600c5eb08212ffe1a9827a97fb14242f5841497f704a40e24bf98a1210423a7c7b50e9d2fbe3628744800b00140018bee97ef1ed43864bf5800a00042da823497e7048c0e24bf18d9a1d8a3c7c6c70f1d2fbe18b85ff05511c6636687188f6f1c2c10347538ad615c42b78baa84ef0d4c13b470f8da21d4a385c70b0f6e1c3a5f6c7b50e112d1e0eb809f0325178e093812b0055177e2f185330bbd04a609481250055047e08f811d00552cde031821493f7097c12e82471409241e561826513e9240e564826513f5205e2fb85f316b1205640a8b4707ea2cda40ac3e507be2cfa0fac1e103e910b6481842d120e10c440a442d885210b420c8816920710ac217841d12052f865f68a4707e62f825f6c3f507e2290a5f5c1d306ad) (ReplayFast.packedGroup 6 0x2e42603c507180d30561a88c148f2b07ac3ca4c39826230de3be86e78f621b9a13dc20f042a162413d4c35806a0dba513ca2706dd1c863d88720986705540c84c2f8c1e30a61b787410f4d309e06b884698471b7c3d34c218ada0de213ac6a304ea071260ec0630b1e0e7260dc0bf017a00aa1b7c35b06dd304e00b8537015530461a8861d02420bd2607c4fb0d721432600c4e70a31193e35c84cf01e62e743278c0094c7298c23e847914b9298e5318485173d11ae1b4846a94a72b942428a52981b07a401e8b2f0a6202aa600c1cb066e052c0b7415f82be02d40e246f58e721bd25decbbd10120a544064bbd85260a7443e451189f61442240cba314ca12045ef4ba986a2048417847af8f621eba5cec4fb039a133c286482f860e0c24180882e92f715c44bd48c9854e2196386873a908f0d6c01a80f7144e0dba235c60908d520d6423883490b72324432833510b511ae076846a91930cf419b88c8972314fc00f8214865b0d3c196488f807a015c03747118b6a01f429782350f161cac3884847860a0bfc4474835908e0bf441a4b5781c611b25a8c901165d2d3e00d806e966f0ae4015823902ba0cba597c057042924062c685890d450a9e0f382a690cf219c19b8900963f194c1964b0386d211aa52ac56f01550cbe1a7832e943f0d3c329832e940b172c049824284fb0d4c13e4a03940a280c1268a1e940b098c1248a049473155c2cf4a3583ca01f41184a2b8bd2179c2a743e1946a0f8451583dd14950f8651a83e107b628ba1f0c3e1146b28ec51c83f1144908de1f183df1751020e0f28083046d1d063bb87408dbf1ddc36f4a278e861b8639586e092f7012405546438b1e190a3c0c0b901a51d8e35683568e2f157c2da81e500fa301411a8bf70df918de1b285090a0e0e7231ac6350c6e1a8a389c08304691c363da87168e1303b423746ef8ad602aa371c36500ba03041ce46dd85ce190a36acb9907ea28f2368c56b0d9b010c05546c981160f2a363c5070bc600ac0a881c48c9f1dec326c7bb0ddd07ee327864d0a9d02ae0f481fa814f029c00880aa842707ac10946c581160f32321c1eb166d175e3218b9d0bae2e42321c64307be0f745204643977a0fd451a463f829a12b22ebc3e507ba289a2d9c50901823002296c08b079d10461b2827d0822018c1ce452b8e6a149e3c187808a2b010406e802a89ef140c2748518833714141a7865b0d4506660cc81a90335121e24280d701f107de2ac81f6800b03341dc8072800315440008b530ad615a454b8b3b03c200dc00281f900022d4c2b58a970ace308a222c26903f100160008b530ad22cec2b38b5507ea283c0028445165d001638186cd0f4a00045a98b570ad22cec2b38b550aa214dc29983dd183a0fc45a28b51000a0f3c61284af0bfa2d3a222c3f107d22d445a4818f183a00045a985691676159c5aa83f5141e00e460c43fd8be2175a1c5c43b0a390ac60f086fd03ed082632186890c7d05de0c780a8827b07840fb40a1831602a2018c7670f861b8a002c48508fe11e452a8b51169e038c104400180022cec2b8856d152e02845aa4001800200141588b50800b2d5c09e85fd169e000401085370a6a00145a2808b041212bc507846f0062125c0bb83eb169105de5ab85fd169e12bc29585270aa214dc29983c907fa101c5a083a306de0e2c5f7873a800b2d5c09e85ff163e17f45a7852d0a5614a4000807b004200442a885390a6a25e44be83df141e021c0448b0307ba0f4c5aa8b490ade00140668a9702ee111459787b70dfa1c1436286d10e1a1d0411b83150572121c16c836f073e3032243c087004214dc29a897912fa11c4242846b14aa04b43138c0d0762128a222c18f015505de12780ab031e2cba09ec001027a2d542b68b3b05622d440bb8b030112024c61342b187e60f6c60d41778aa204f45aa80050ade2a5c0bb87050da21d042b68b3b06b60004010801916ae14dc29882b1168a022c1048a0f06de0fac1cf83a318222d22158c551027a2d54002856f152e05dc37e86c50f0e1c34123856d16760d6c0f0800100f6006429c85370a6225e44be83df07a616ec5078b490a5e08d40438085019a15e42bd826d16822b4c10b83b1073604b40e285150889082629b853508e211e46094177844a091c0fa413d8002028454b8571183a2cea057c5370a620ec41cc40a18b9a00042c881f10ae6028409e83b5015d04f636a80af87ae2d22050c001168a022c507802f01262c0c2da85910b9a07c42b9897b03c201ec00885510a6e303c38186cd0dba0fbc1fb8b4916a20ed41b98471090e122c5a78a5501b202bc07c400196ae154429c85370a6600041048a9703c21b2459d856d007e2d5401580a114aa00cc158813d15a615ec61486fd0e061b14366878702ee0d7c2d9852e827b2d5c00085390a6e082454b86c9167600fc01582b1044a04f20bbc17716890ac62fe85ff169e03b458f41838cc6120c308413d84122a5c0508a5500662d5c00081e10aa207dc37e86c50f0e1c3438186cd0a7214dc3648b3b007e00ac2b68b550a6225f409e8b030b6a094c0c18b4506be020c29782350af209b45a08217075e0e6c1b9845f180d060e2a885370a6605de3b183ce827b00041048a970d922cec0508a55006607842a881f70dfa1b1438b85390a6e00fc01580d50a72)) (q (ReplayFast.packedGroup 6 0x328630a81190939327e35d863c993b1afc31e4c9b816a02dc0154c9989d21afc417415382a605440a4c06900ca00aa04bc097029205c218ec14b0c920c7208dc61902360b9224dc1190c2a126a64bc7070ded145604481ed0a29325604480a899130c0c6444c938606045c30b82e493ef099412f89f69923099412f89ea97c3284c12e8a9a87c32b1c12e8a4c846f0f8411b8be11725241e483825f04ba291a647c12d09491eee32387ba991b074409a4c8b8c2a18c2644c1171215039e07580e70389321e5e28a4707be2e92642c3b5007e01d2415c4d109a620aa641c5d11709314e1da8c36922b0ee4085490b8d6224260e88c52903f003c00c80a8903305541a28190886b0d3c0aa81c4884f05541974425884e245441084251215109e40c8435084e242240cc81f0846206263ac5eb0182104a50fc11b18e916be04485c3048116b61a48a1e821716b429885ae817f02fc105827c82030404085802a88b7116c25046cf89f60464367851098ef17ac63b4c818b92090a63fc6470cd531f609282f098f709dc11c8128856b0ad460d475d8eba1dfa391c12d09451a1639186848f771aac3dd4c79983609f225bc36906ce12da63bc0c104f931d630c82e298e716cc50287c498e3056c0e24c6f88b6301a3e2c0c10f8930760228c1c98db1edc0374c37807e0dca5cec1cd01e630dc5ce4c6b82ae138c0cb4c69816a034a627cc4f06dd30fe35e8c3e985f1d9c3bc85108e33082c15a802a8d8f1af461746c3813a045604f86c68227045408982a70e321b0a633c15102a600aa632c1590389318e09184a2943f055450f4c37986e04da30fc61f0d45167e2cf8c618f1e1bfa62fc7350a4e144262ec4ff0dfa07e262dc14b066e05c262cc4d50d560aa262bc14b0c920c7a62ac5c3047d2fce2838bf28e971d2c3bf4105820a03f40154c538a2230dc09a4c5184ee09f42f38242989f1c1c3a144ad8c960ef4256483586ae20d409a4c4d81e205d2625c37d0c321efe08d849c8e9b048417a46a98ba21aa426e814d0c8e0ef4335874d09591bd637a87be9893192c18f4c47829e12b2622c12105ed310e02b82128f771eec1544c418b0a084a61fc1d909d6146a3dec58f07351d363a687bc987b07540848192987703cc0b746eb8dd61dd2618c0b917fd30be275882e981314ac1544c018242050a3e3c6b90f8d2d4604580a8871707741c54b378876077c28e48358dd21cd2417c1d90a311f261be83a88f8f0c145f547c58bd62ffa3e1c0b900e51f062c28b2e8f7719ac3cc877a8f7312fc28c46cf8d9e1de23dbc05300aa07123dac5670b4d1ec600c806e8f571584617471183de2cda208c353082109d61a9827483cb079438847a5803230c213dc1eb04f51e7e0f58b508a1b1ac428641838ab6060a3c1c56318491dde2818c0082bf14140af423787ca08da3b9c82f10691c5e13587168e2716ec389463f89fa18fa03cc1af00f11ce60198c088a1f158c3db41f783c207da243c035090d001601c800484670794119423583ca08d21e2c35f07890aa627d850e840f078c10341f383c207ca118c1e5046107e60f081f883cf079c15442a583ce0a9222ac36108a90e3e1ae838e88b30d8422c44ad89fa12b2201c5010805069e39c81a68e6f1ce439b47298e721ca2391c7390e451bae39c86ea8de71e0c37947598f061d623afc7830ebd1d363c187728e571e0c3a646e98f061ba2006c72b00191c1e39587068e3b1cac38e46cb8eee1b2a36cc7770db11e763cf879c8ebb1e7c3ae474b8f3e1d2a3b5c7b10ed51d263d887488f331eec3dc476f8f761dba3abc7bb0ead1bee3e186fa8d9f1f0c367476d8f861db23b3c7c30ecd1d6e3e1875a8e4b1f0c392471f8f861c7a3c5c7990f491c563d587148daf1eac36b452f8f6a14ba27fc7b509fd1d863da87608d0b1f2434247898f8e1a123c3c7c50d091bee3e086848a5f1e1c29746f78f1614ba369c7890a5d069e37d81a68d9f1bdc0d3400d8da60032365c6cf00191b0e365800c89ff1b0c006444583c2156c2224047808e122c1bc44ab89fa12aa24dc4ff0935126627f8498893b13fc24e44018a021002202c5010809115e1b08456984313ec2864c1d86c63082607c1d3181d2cbe0f58b2e963f0d3c58f4b5786d22d5a36ec58f0db9020e2dd80828d930d9c36447098c121c22296c3670a5930162af8c0489ef076427b40af80b202ba362c3670d89300e2b88c0284f30d4c13c427f86a609fa20ac509082908f60f6823c848307b4120423f83da08fa1bbc36306ed0dd61b18374896b141425a437386c60dca1bcc36306f10dc61b1837087a30d9c1e843cb86ce0f2a1e4c3670791103e284840e881b142420644138a12104a179c35105e50bde1a882f685f30d4417c446786d2119a198c34f06610cae1a7832a842b07ac10a421183d6084210bc1eb042d090e0f6824288df0da4237446986d211a2107c1eb041d0e6e1b2839a894b141c25244a38a0e128a250c50709410bc61a882f085eb0d4417a42b983de0ae2122c1ed04890e761b2839c87330d941cc439586ca0e521cbc365072d0f361b383cc879f0d9c1e7446d86d211b224fc507093d14662818518897b141425e44b98a0a12e225bc505096d12ee28284ba8a2f140c28b451b8a06146a5c8c36518391b362b786cc940b07b4502454d8a9a) (ReplayFast.packedGroup 6 0x7de1188951009624a40fb8945090a276a0fbccb503fe24c465a895b01ae159401b895712ca17fc0fb829f869e1c1438186df0f1603e46628610845f17fc15381e70c22183c16e82df18ae198431987af0e4d07fe0ff8966845b166c14f42018bfe035c37e87050e061c3436f878b054e079c24380f70c22183c16e82df0632072426e86a702e218cc3d786f083ff091c1168957069e0d4c46288b9054608bc2b2803706b6078c0ff820119a908b61a7835106a623d4471822d117d08ce06d8232892f159401b81f88467181422b4231931224a44a8804b1336259c01b85650e2a1bf43868bf7092e08c41278cb5126108c6118893119b2261449f83dd129108c618b84a7046608c4294800b03cd129e1378956892f00dc2b287150dfa1c345fb895701ae0874127831703ce14a41378232843b32d44b1408183ce1c7437b404d83c60204026800c81470d3c1a888f90682217a025c04b12a2129c162821d1982255c0f182c1057a028c2fd896f126a25dc48f896b06b600d424285fd01b232d4122895d0f461e9c2da87610a5e1d0422a85750afe0dbc24b897107d20f741cf839512ea101c4b945fb81460b0425382c5043a330466e85fb06aa24da2fdc5fb125232d43c1835512bd1e0e06c85fd090a00d44ab824d04de308c1a88353116917ee1aa8986894f129c15e898105820d544c544a78d9a129c15e891e8b772fb410344a785820d54490421d809608742b0894f05820af466f421d80962554051c2c1057a263c1aa89828097012c2b2899a8097028c4cd821d0bf624b44cd80a3009608742fd891b1982249c23d80d9006e17f42dd813d094e1c1438186df0f1632e22fdc5fb12891c562dd813c8bf717ec23d848513991c4e0108013014917ee01b85bb027a1c1436f874106de0e7c053816301f604bc01c807108570064052429f8072333a10ec0a3128a255c389821b133600dc02581f1198204f438287030dbe1d043c589290bf6087423d89be843b255c01b821b027a1c1438087150e821b7c1b78957043600dc1a78351043a0ae43c180d517e9087606189570a8608742cd8965085609bc123829e8f0700e41a783510572184e01080a88bf712141b7839f090a330406686130bf6183c3148925021604bc67889c68c27121417d834f06a20ae467580d50f06184c07b492586a21dca309c4850c251e0e2428cc1069e0d4460580f9136603541f483e7057227244e185430a6a19e42f04613869e058c1848cc30c251c4e4cd80a3009616ec4a28cc1006e276c4df84a7894e04f2375c5670b4916ee10c8956894f17f423e80d90dfa1c1438187610dbe1e2c22a8c0b01ee183c30881c90d4e2c5a122c47d0bfa3092051c04b057e0b0c66f8957006e028c3d4870703ef086409e40a392520b0c15f8ce50a6a150c29e8cc1014607dc314821d048a258c4c48629006e14d429e850f0e0a1d041b7839f06aa16ac4bf4245806e255c4ef8983043604f4382874106de0e7c2d2421d869e0d4c12241f79982028c67285fb0c1e276a051c9db08f226fa025ccc112ae08740258037014633942fd82bf03ee1c0c37f878b0f1e16ec4ab857b0b22129c51c45bb924e24b42dd891e894f0e9c1d1839f094d16ee23c84c78c5e183a253c4a7019a26d2253c03b00e601644d140a3928a012c01b835b12ae15ec10e8cc103c607dc37e87050e061b7c3c580a3090a26fc3b080d90bfa302c07b852f08aa115c3078611039204641e08647098e18fc31786eb0269028e49680a3196a2592051c03712ae08740fb8cc1137e1c143a086df12ae15ec1a7835101b211ec07c836f02c60e9c25382b900260084051859b819a26f2253c5fb06b6255c0f186fd0ec214bc22b85b50b76129c4f0852d1361012e4928957043a012c0fb81f3006624e465a82c319d1012e49286fd0e061c0437f8bf717da1e2c38a878f0096267c2f8899f12ae15ec10e859b0f062682025c03912ae15ec10e898512c21c4c2ce839f12ae15ec10e824704de081c14f804b018601ca389c98512c2255c2bd821d03c617dc123826f132a081c38980cd00a2264c4c88407076211024c2c34f06a6170c12247839982266431785fd12de0aec15f8985127211f43c14cf38bee1672678c0d901ed273666089cc99df159c2ee4ced8a76176251cccd3147133ae16c8ce505a133a64b0824f1309339e298853b0bb933961a7835101c20ae2671c6670c2123f617e88fc984f12146134ce188e20dba66fc96f19bb0d544c242458112091266dc78f0b3933661a7835319af172c049824499ab13fc15849579952255a2cfc5590b3e07da10bc35106a6163c031821699a725e44ed862f13a514b62e0852c99a31a5c347865d0cf618442b6847106f1333e03880190145333662781f8999712bc296439b80b20e6a664c679031e0d32663c163069933160b18cc38cba0d32660c34f06a203b430482b8997f00fc1ba4cb5869e0d4c65a4cbd85fe230a62ac34f06a6315265dc5ff01ae308c153871b0e1a1b7c3d18cb981ee32de184860e98470c0417f80f71846183a36bc6d70e0132d6044823c82d700cc07b816b027932ce30280db08a932c60fc860f195f1e2c38143b7807e0edc1ba4cad807e0de2655c10d028532a61a88353194f015c10744a58a7a0e642524ca583da07ac13c44a588ca1292651c68b0a39))) (q (q (ReplayFast.packedGroup 6 0x2b8c4a5826d051a17b421b88088d0b0b2c52d8b890ae22da44c685510bca07f449c894f161e1c644378b2506361092205c3a3081510962ff8485006a1eac31586850849257602c83988c5b1eac0f382a70c2218b430b84250c921a124adcaa10d261a2c43e822114ea0b7e33e82de92b30a3c4aac33f1165253e29982bd0f7525061658a5b0d261a7c345822112822b8a4a6c94d04c609844fc494d93da0994550494b91ea0144205cb6f015f102c05749398a6614c449c494393f229444a181691095252615e832c92872ef419c80d1186621ba16fc5330a62015c16f87bb053624ea4a0c0570e020b7c16d8b25127f035c36c432b8d26010c15e832b065a02240aa8c18927b22041a0884a911f1c04066830b111d24ee4708339118d0f4633288e085471a4c151832b065a09040b085eb07a124e61398213003209023ddc69306560cb4139808f04811e7e17387008e3314d429882e705be006c15c45558aaa098c1248b1a8aab2e041268b0888231b8c208422f8c0a08ba12cc1ef0e31079612c81e4898f155426345cf805e173a122c55b04891c9e26187ba87c327dc1f0470199521e7a34ac4c50e011436019813c89f7155c34a44ad805a1c9a0a7c14f09590cee27d850c863b0cec18e493783b231aa0e6c1cd18b11ce60f08738926b1ae45f546ef807a1bba499c1a9036a034a498c2870fad1e9625783ce80a7022402980570f4a24be628823c924b130460747238c4e1c8a1dbc569076d0b8e30b82e2923f02240428bfe8ebb0aa43ae84048a2f076428b45a58a7e14dc2d244a58036049c25243d18b8a0f4248bc5870731017602e81c491eb15ec10348e3857e0aec0ca48c58a1202ec0e244b3836612ca45cc1eb06ca163c0fd44b383ae064c5a3809d023d024604884b3079d225e04482428f2f1a2c349867a8eeb1aec31c415f83b6057c0a4850518e10bc619681b305e11c060a681cd02e11be60e58c5a8db317fc15346cf8d620744617849a8d2b0e8c61a46638d9226ba301c43d136d13c601986f9027910fe066843e89df107444b448b890a183a229c34b014d110e456841f113110b62ac8225031a318409e4425806a0dbc39d870d01ae0a9c6498846856332bc09e408183c20204297800305610ff604482408713141c2848396831b15641128cf2818b0e8c4ce40b3831a22d44a380b312a627640c680c507ea26721b0c57b0af21dd2062c9dd117202544ea80c50d361a3431c8695091619ec2b889d511f2070c28181b10a12034c21289b90cc617c448b40c58596114a059c18d116a275449686ff0f1e08942ac818d0a061424059891f129617c41f7859d12860e7c21e40b393aa02cc49686fd04ba00bc0f085070a0a142447a83cb079201ec00c85b10a7618dc06285f111ae236446787f907ee27141c489a6818b1c1c2ac81e1139626a41b085790dee17f44f140b38d1a275434d80c5091618e4462869f13aa24b438286d903862ffc112825d005e140c28385050a120f2c1e4807b003214ec31b83fd082e110c21e80c300da026c43f887b10ee21e4439886b105a1ac40e6814d01661b3a1fec0950386140c0d8850901a60eec21689bb07ea265a062c92d0e021e5c38286d904ba00bc2ac85030a0a14241e584f109de0f2403d81630cba16c404d80c3018a110c1fe89ba831b180c4a3892f124a063434a868d0cfa238a0c6c5030a0a0632492c48b124924be48d8924925b00bc2ac825d183d06360c684f089e7058c32e84f2924f170c1214469891211a2492c99d12430f7c4d7491f8a0e14242bd8579125e2e4449e445393ba18bc4be438988a60e2427f47758a0e14244ac8b9113491dc601d813f0e53015c03a460393a20f8c4d741a78a0a1424364404d8bfe1b842b0835b090e035c308860f0392053430181e7054e1324255833b022e1dc43ba87210e52069c649804d18ad24762988cec923715b402348f9876a32fa47ac5070a0a14241e583c90042150c23748e38a06141427748c58a0a142404985cb07a122fe1a5867c9173141428483cb079200442998378816302b405884fe8e13141c282870888d3141c28280e308d107fe2ff80d706de1cec3a1873f0e1a1b840ff470986d21c2245ac5050a1221a62e083c8872f01641cb46038c0619240f347bd80c61ef242fc347163d1e9e2c183988b9f099c2e7478384ce07e2393c16918151c7632884b48de3199c43445fb8b8617722e7c1690df207e22cdc5c10799148e29d8212894f172c1e7431998c207d2122c24502d21e9c36f8c0a85bf0b9c10a42a38122024c197429f8c4e323a118c059073908be06d81e7046207e2100c52303f107de02581f705ad07fe3c581e7090e0cec30841f792a207dc238804b0402247448d892d0bfe035c4ab821903fd08064a8899b03ee012c1008495045b0d3c6644201996a159401b835b08e2255c0f181bd0d3a080449989311292253412985b50bfe07e437e87050a5e1d042ba857f06de24ec1f483dd073e250449f808b080e0f2c22d8394840332d42b2803708e2259c06b820112ca278412981f90e0a1b7c3a080f901ee0dbc0b1812f07d20e7c116420193ae0ccc2b2803712ae080412f81f8840317fc06b835b03c61bf438287030e1a1b7c3c584870c22173c297857b040208ba0fbc1f7133508c638686fc83ff00cc2b1829f0279) (ReplayFast.packedGroup 6 0xdf443b40b18be22b0a027c32b117a0f4402781e4815b073c407404f8ad615c4199868b0d320b1c16682c110fa18ec14388df11761acc18385eb16b62cf452b8b21119e121446a804f06ae24d40e588db09ee2162027c3dd0fea1fe42f2873507d21d7c37980d70bfe121401a84030802013c05680b10d961b6c3d1871b01f20fd40c186f903cd0cae19583d1117a0794356856b0d321a2c31d85f30ae20b04324895912c20c244ad874d0602253a4b0cb3d07ea28424acc6990d1618ec32486930d3e25644ad874d129e03343808b4b15e20b74594495b853620b24acc309019a2d2a4a7c29b10d925360dd811f1293022413b4943987214424a0c37d093921ae145829b10d522f61e885f1065621f411480008ea7044409a43d183ca0f442b582c717d21d4c2a88b59059a0b045348b2d006a121465d43d187a20cac2b586990d1618ec21388de911f303c295c52b1269203e35c8c5f126917d6273867a87a315ac0f2868b0d320cac31d86ad06660b042fa85f70c9216542c983d110e210ec43d81d30a221e1439b835706020c24436874d1059192614d887e884f00043178be687a32d343178bd886570b1c0f242f185160a7440742a38d161a6431c41e583ca109c15183d104c60bc4546829504c6093453d8533129a0224120827314da087c19542f1849a098c132868b0a661a4c34c856b0c762cc450e8b0d112e0224120827315c2087c14a87190602223415582f087a31a2c0f2842705461a4c324888f117a0d5433e83d1153922f645e887c9247043416c48bd951a1a2c34c83070c7a237a447c68b054614cc3498a9f111e15a433e85d105160d5445e8a8f0bd60fd41ee89eb0d8a2a4a447ca9f05460d5454c46498d161a4c34c856b0cfa18ec32488e111be223c1aa866516b5223e2b58b31060e21f2151c6930d1619f4151888f04c6248c47086651589248e1318648911f0a8c54f480987661e9e02c87a68f3f0a6c44046fb877201da356c29d05362022151c6930d1619f4151465f8c72237a151c56b0ae214cc32f826504c6093450e8b67161a225c15e82a307ba2dda32fc56b0ae214cc349865f12be0a6c470893b0682250442c468582aa0cb232fcb670c9221f41ee828716ee22ec2f586c507ea2872324c29b0ba22202213c1e5158615ac5f142f7817209da124c77f0f3a17e20f2c24903ca109c349868b0cfa164434c868b0c76093413185f10c9208a44588301061218bc44688331622048449c82f68c93093413185f115fe24e4566822108110a2640882891175109e2f8868b0b221a4c2f286990cfa18ec47088df0c920d5449d866506822164213887d1272088456c46498be221f435685f104520a642cc896d166a2044465862b0cbe01b437d883d0e5a073c3b142498c9207943cf82490d261a2c33e829512aa08a4342893916091e7e2c886990d1618ec5c48b330e7b18bc1148719852a22c2324c1e50b221a64345863b0c920d545aa4685844208a456b466191020ce4437464997122ccc317822910fd18b63168aa507ca27ba316c3f507ba27c22f6c3e907de27ba16fc089014907960f282df0be20cac11085ed04c60934536893914f517b62998a9f0d261a7c345867d11c224ec3328a770aab1e7c3dd432b8d261a2c33e840a85bf0794349868b05be0cac2fb895b0cfa155216fcaa10d261a2c1108a7512722a1c12482de8657079455e8aa1065625341248a87011210922aac1e515420a544aa432b8d261a2c33e832a884b0334197c03901490cae0f28aa10d0a1a4c440833910de0cbc1968abd0b2215cc15f8943007e15520f2c6930d1615c433e81e50bee0cac205822107d2109413188e1127619944a78aea884b14cc29883e907de0f5c56d8a150bda2d7a205c40910f90cae0f285f70d261a2c33e832b081608844ac86930d1619f42b885331276253c57483d312c9102e4a4887c865717dc16585710aa22da45c48a5b074e00d4242862d06de2b8c39e857b0442336a0f2c6930d1619f42b8840b0be20794131895f11c224ec1108665129e2bac57a83f5065628020f2c40b0be21a4c345867d03ca099412684090442109456f89fd159600f42aac0891859109649c8555111e280a204c5d5116507962f885710a6621f4470822103ca2b6c56f83dd07ea2b7420489fc83cb1fe41658939129e1c6446386490ae21544298842516c22dac5838b230bfe02bc621888f16ba09b450a857903c9109629985510bca0f741fa896112d6198444789e51246281c05784250746285a447c6930d3e1a2c447496b94422de4204c4090d892586299853114322dc42f6cc430bd61b12205c6930d1619f42f6840b12930a544ac494182aa2522205c2cb0ae215442988b8116d22e2452d840b006a12141b7873b0e7a2fb4386878f128218b4571857b12960a142ce462d8ae22da41658a5b006a15445c4848506de1cfc3c5873b0e1a26342f281fd129e1c6459285ff01ae18b22f6c6930d1619f42b885330bda257c11089611276253c5798ae9065627fc1ef8965857a0a8c57649618bda1a4c345867d0536257e3498881067221bc4a4868591020ce44378155127917b616585710aa214c45c08b691712296c01a848508160dbc39d870d128221f42b88b69081614c45c482cb14b600d42a8848506de1cec386894110e22fb429985f50d0a)) (q (ReplayFast.packedGroup 6 0x17e2170c5f10bee164c5c0843b12d50ad617d81cb0d6e0d5c39a86f30e621c841868311129e256c08b82e10542146416b84bf1899082e14b81df0d1621f40cf879f10d602e429b869f013a027c2e88151056a1924189811f071610d44b5810b0cc2164c5c341518d421a7c0948435038a31440a8820b00550ad643585310d16326443a82a30ad2168c417896b02fe0db413a8ae4810321f40cf879f10d617ac439829701721adc17d85370d261a7c0e98423026e075c04e809f010207f42688c51055210d40aa877d0252178c1968721129e21dc1508a1e833f1a4c345867c826f212c3cf893d0a560732040c87d10d60a5c05c804f0a6e1a8434f81d7013a027c040811f02a60712040c86b0bd621cc17d80950a6e1a4c34f868b12b602041898977025210d433e8660810321ac2f588730846074c35b82fb0fb21544349868b0bca0c3433e894f0f3e045c2e884d105521df43bd877f0f0a1c843ab879d0e6e0b9417083f90bf21d8c2bb8601077e0ce40404133826e067c099416f834205ba13ac6930d3e1a2c34c897104e90a2614282f105110a5e38586ad10fa0a6440842919352018c2f5891683cb0c8416a405380722522027c297009e0794029868b0d320ad42b587f912720a441fec63d12290a464d38291043e1c2c44380b901a60a541fe42b58d161a6415a83e1134e18ec39e890287fb076c03c8820856b1a2c34c863b05821c6400082b505e60a54147830111190ad634c868b0c761c64349869f0e021d344cc85d3084e2f8a029c297009e079429b85330d421a7c01c870b110e014c06680c7019615a42b5895907fa0bdc3658973112e02240e282b5023e01d42d1877287fb15ac2b488870bd61c2c299893900ae0ff44098295132e01b44d887a71015265e03a89990b461c624acca9b152a0fa4547405383ca013c14b89b3007214dc29986a10d3e1c2c44380cd018e032c4b2805312b20bdc36588970112071415a811f10422656114821f14e5256649c89970d161a6431d85730e322564317899480a709b401c85370aa214c4350869f15362a641268a791272022402986cb14d600ac0e282210af604742f180750dc60e7c548859d00a21e345f688f493671c2c06580c7019a221c2b880390a6e14c4350869f13660bdc36589730112071408f85e300ea1b8c1dd49b38e16033444385eb0d321a2c160857100721a4c34f870100ae1d3460a807517220eea4d3cc911535205e40b8b4d0be22d2a4d0c899083622b24ccc28f13270c24419496d80be0852410c83305fe2232405c3a110151c6614787188ff3264c4cc429783ca0b1c0278907009e0a5c443870b0ad2079416385370a66154406580cd007220841cf806d0b460c4c16482bb05b61fe44b686cb05ee0ad444b496d8a6624e41fe83e9102520864de810a902726cc556480b94fe0934559472785262082220caad13f20f7c55b4409906622cc20488ad115607443934297809e0794163896d052e0334483429792da0794163804f050a17ac22083b50ae50a4653a826513cd0a164098297050a0a44405470b852a1c2a4b6c9bb03ca0b1c027888712da241c4b7c06b00da02e429b86a10d3e032c151831312de0714174812901120bda4b6c887017217ac16382fb0666269c0658039134225b24d3c8870172259406981c703be0a3c4d349bd81721a4c34f868b019600e44b6870100ae0c3c03a49bb83ca013c16389650e1526e655e826513e526ce1268a7c910f0a5444349b1852a0a3c44a4997932e2b1a443c28f0502221a4d4c0630425269e4068443888622524b8c05f12e1268649c899f958609345414999950e092c4fc4997849a2a124cac24d1511252605280bd817a25224c9c265049a27a21fecabd1322099413983fd13e5264655e824d150117d6349868b0be91b2e0da86cb04ed0ad615a81bb18f50ad6350869f0d32071415a82f8931f0a04477481385260a04409480d901e22b2385c293051e2032371c5eb0d421a7c1ce86e300321c2a4c6c5eb087902c65e785f117a1013e058804f10fa22f446f83070001024634586990c81013e058804f012207924c5c011003201d24c1cac1044229c2048c87d05f60ccc14c8287102222ec4c185910122237c08586b3076601b441e8313039e2c5c3cac72311ad02462b485eb119e0bec29985a311962b0c04888db130e0c4441e4091817217ac350869f0d16077c28e8519019a18b43c8809104ee1e540e24987839e107c40749838bd6233c43e86990546237c4c1806d0276019446589170b32128c558837d11ad260e17d83330d161a6441e8313057615cc01f898100ea2cdc4bb88da9303015c02a82f892ff12fc33d4977883602b24bac6410c911d1608b89088e170184628874504ed081e385820692db1a8434f82f712e601d409d81c5011e25b24b9c6a10d3e00643db896d92da0bda4b8c2e9042925964b885f312c925c656385f7157925be043817d015125b61918c5092d70a6c43849658be22aea4b0c301106d2566601862f159122f634586990c79219614d832b90e60cac438474b8f921c6e3a585108163013c38d80b0906b01b44ad47f9955a2b245288a8b006a12142ff80d7054e21941b7471b8ad21c6c56147f5839e20d238dc5f30d5a2aa455c80cd07ea27d2058c0b115811b2e191808f18a10f4619182428657) (q (ReplayFast.packedGroup 6 0x13a13ac4d70cd9082e35c890883e303a40e241cd8c2e045c3d941cb8f2220545098a0907ba282a0cfc037005e28ba0cec6e90269046e2dd86fc80f31cac3d0405586660cb2027c055009e07c44838055052e013c03c887d050e088c1128219117617ac05c88cf02360734069806d038e075c0ef883d10b2236c26986b908360aa43c287370f8e0ccc1a0819f11c1046e4678537119610640ce88db03be034c05781cb107a051c46b837d02361d1c1d4411b8d42179438f875b0236100446083bd0242057c46c41cb839e02bc3458519097e082c27484df09ce216446c88e1077a0d0432381cb0ec5082e349869f0d162354629836d171a2b941be87950e0101e614d8078839b0ee41da808197c629141fa8ba280f30a5c43580b90bd601542f288730d6e107403c887b03be034c057843b12d6020417d81cd12b6051c195820b0d161a642c8859312e9073617d8699061232743244081852e015403c887b10d602e40ef80d3087625ac05785eb10e6107435b85e50102256c0a3832b039a082e1d4841d0e8e1d243ad879b080217e41f283dd146615a451141cd8be2164c5a183110c9102064b5886b0bd621cc29985e5039a082c04081cf083a1adc13a420b839e25ac43585eb10e6107435b85e504160ccc13ac3570fea1cc439a8733034a1d243af879d0756100c1ee85f8841721ac2f588730d261a2c49b83c910f20ef45e285d10f3e13ac34041cd8d161a642c88593026f18e4324407990d602e42f5850b026e01e40ed80d300da10f203cc2fb10d617ac439841d017214cc3458699105a0c2417f8649129e18ec2b485a3087a034c2eb8079079a015c0088074826f073441a886b0bd621cc20e86b701721a6409b80d3015e24240888119094621da09bc1d310d617ac439841d0d6e06ac0eb884b09a60aa43bc87850e4a1cdc49a8333026d0736285886b0bd621cc05c896b087a034c0ed81d7105a261c040c3330101072e31f876f0e5d067635c81d3119e232c20f819d107a019448b81470e96235a0cec41f0d7214cc34c8909130e044408b83331182067c49d82ab0f760be20a3c69918c504de4258147033e04da0a3c69905f60bfc4a782f5033e0a841558881063a21ba04bc88710d621f2040c19f1279015614b81cd01020a3c0278081110e01540ce82950bd6097c12d809503c214cc2a886930bca22643f188ad10a6074c35c86c509a6106c154877b0c9a1d5c34a80970df205cc0b883fb11562244019850d034605140a384bb0dfa1c143ae834709fe1d0427c838119c10676123825f04b62c3c0bac08902a300e40544055852e020444380b90bd6013c123825f04b614dc29985310d421a4c34f81d7013a027c0a886c500aa082c0ce817d031e06240e284bb096625b414a81750446086456b4175913222b420d840880ab027c0eb80b90a6e14d429986930d3e2c3c44b843502aa0cb407280550e21020614b81cd009e020411182970536236c14381d30d7222ec2f588cf02ea067c19981ca82eb08641118174833b02e429b85310d421a7c0eb809d013e05f41a481c502a206720e6c0cd03be328a0e5c3570e6a149c0e581cc841714c41054175850e22ec2f588cf0d72074c470853702ea21641a084d506ae1cd429381cd88360aa20bac287117617ac46780b90d72074c470869f03ae027404f81511182106c26882a90efa1e143908737023624d446b893b0bc610d20a7c6930d3e1a2c2aa4081812a0a5c027887d10d617ac439817501021b1c0cf884b03960d1c3cb886f09c20ad443c86ed0eda053a040c297009e21f4040817503be21ac2f58873017214dc29a85330a621a84349869f11020734425893d04ea0d3436285d10d5221e40b084bd0976071407384df10ea2c0c5f9812b025a256c10a894f01e60bdc17f851514b109d6641887c839b22040ef868b10d617ac43980b90a6e14c4350869f013a027c0a8894f0ba2107413a81cd02fa063c0e2851b12da25342f1843b12b61b8c43282ff168509d60ef886b017214dc29883550cc22d3421a843b0bc60e544328b42839b03345c0417590d617ac43986b7012a21ec0e9817504ea212c0e581cd0ef6193437c886f068e067a13ac86b017214dc29886a10d3e075c04e809f02a2067c0be8349038a06764b68c5082eb21ec0f8888110d617ac439842303a61adc04a85e50ba21344154877b0efe1d5c3ce83fb0bf20dac2c8857282e705cc0ce817483971a4c345897e810321f443585eb10e61adc17d8095052e013c2a885310bca07cc381878b01020ccc105884b03960d5c39a872f0e661bcc3ac87990f3a107415a886f068e22042e884dd0bf219ac336817507f609d4322848a856b1a4c34583150df225fc1a6427590d60a5c2c8859312de25aa0e6c4230552073425f87971101082e05c81d7013a05f41a2827518a10206027855103e61bf45f6887d0d6e0a2c43582fb052e14dc299819f0f3e020443d820b03fa0bdc44b8089056a212c49e81cb06ae1ccc3ce82e50be217dc4a58b80856b077c43585eb10e6140405c86b705f61a4c34f85e5013e10d40aa81510bc60cb44a788770542238c30c8a1f09c61c8443c86470f0d082e14b81df0d1621f40cf879f0d6e0bec04a804f03e2082c425893d03960d5c399879d056a192417082e585ca077c34584170a390b9635b85e50ba2) (ReplayFast.packedGroup 6 0x17ac32484c50612068c20f845d16a6301c18941a392b619241848055098a17ac02785e9073e16a443a820b0626068c1ca84e084170e7c1b8836d1679068e02a804f09160a5c1cf81458d3204b425185e70bd217ac34c829107320bdc17c8019056e090a057c96b1195015614b8055015e01b446540af852e0154036896a80ab0a5c3458055015e2cdc46540af852e01543458b3712d5015602a8145107a236c0d188c110fa17ac05788ce8347013c14b84bf0ff628ac21388d705e220f408c887d060a07440278297097e1fec51586930d32237c157860b088e053e09b849a828b013c4ad8145129e0bfc08b829b0bd61a2c34c887b10e6122c35b8423029e18a41fc863d0b22108c0e786b70d261a2c2f2880f1286092419980f10b9a19f44af8404829f073c43f820b0efa1c8417141458536256c02a85eb009e21ec439848b0846109c43b814505e221fa0a2c309096501562f581a300aa140441e88cf11b60bc446080af8836045c35c830512110156280883d11aa237c46d830903a2015446080af0efa132c6074055907a237c184804f052e12fc3fd8a2b11b623542f480b90bd61a4c34c814f00aa05141578b91073a018417c41458bce1a8434f8699025a07140a28c07088e182423182f911b224942608779111e1db419984ab0f76192c46340558352075c42c864f099e231c44782b700a9053e41e88db11be0c240278297097e1fec51588d50bd60a7c0a7450d982e2d4a14fc5e70d261a2c34c812d053e182423182f911b2130444783330f7624ec2ee867c8a030a6c0d1c87d105a21ec0d1850105e2253a280c87d0bd621cc21186b705fe1d12202c2d705661982178c68b0d320c3431e41a390fa21ec2f58873084621d441681cf05e21de43b6875b0efa1ebc39086b7009e122c2f385e50d32192418480ad06660b8c28088770e46301c096837b088e1824231840505f221e40d187bb098212ac325886e8a0304643678c8b08fa250a273c27305f10b8e41680ad06660c240e7831310da045c4a182e301e20a8416944e1873e21fc19584d7898a2ed220fc877083e18543b387ad0c6513162c9859910f912fe0f681eb05ed127624e898289670464485449d844a086457b448b8fae1f6c515443b809e1772213c45d180d107620e899087f7128c1fd849e88432f3c5cc83a31761107e439887f063a21da20ec25f08391026204899e883b2c6c1238abc88330cfc1848762815b0c240564409848e097c58e44038d5624221dec62f179d0d261a483bc87f31a2c34c863910fd0ef655d821915e10d26112822114dd09d6353860d04e905ce04c834301e605ca172c9fb0ff105ce2ea84dd02e61bd4336420b8d6214420d2c2ab182902f605e8c50815f045c373813480f3131443c404f80f20a5c057804f00da051e419828f1079013e05780970bd60a5c03c804f0ada15bc298868b12ba06940ef85df04160a3c4d888991066051c3bb8419114e100c450420b809e1a2c04b8297034a177c0ef85310bd6257405780790ada15bc2b3887d119e232c41e81470eee10220d2c531012e17ac4ae80af00f2013c2b3868b0bca1a64105828f1362226445684431066074c35c8147114e0df4288877d0ef21dac3ad8c4b080a22340d289410c2a1c64187863a841714c404b85eb12ba02bc03c804f0ade21f446788cb11b620f40e986b9083e051c46b837d0a221df43a4876b0752312c1148599044a230446f830f152102be14b868b04162cdc02785670d161a6431c80ae829f233c46d88d70d72046420d8908815f0a5c1058067025e025c2f580b900f2013c2b386a10d32053c147871911320ef445683f90222046445384a3015e0b94429833d12ed053e033812f0a661a8434c887d119e236c46f83050d72107446b800106261c8c05782e510b22e7446a8c6f11b21314447833306820cdc47088c7029e0d2220ec11907f3106c485420b812e17ac14b8079009e15b42b385310d161a644ae820b051e26c444c8639025e0a3c1de81cf0e320ce445380010e460c4a105c5eb0d161a6443e88cf1196082c31c83f88813235446b836d06fa2a8c1128b8e87f3237c2cc83f917460db446a420b860a232c46d841f0416045c08c879511810fe60ef851909ce177a1d5c25b04c227d218ac309025e02b41058c89066a044418a88f703ae10d219cc119063a04de0188134826713541a0888e80f3013c2b3868b0d320a5409b8295052e01e4036895b039e025c2f5829b10e60ce4099887a86730a5c03c868b166d04ce036895b06121794211890b05e232240d281190ef2253c1fc887680f3013c2b3868b0d3218e414a80970bd60a6c439896b084214c44ae86b7009e15b42e685e50c920ce42c9807910f617e443b879b028e177c373874912b60eac184836d026621d407884e709290b960eb82e501a501e621086af0b2617e403c87c888070db41be8aa3171609740668a228493108c0e8824888032f0c1ef8a4487f7049c23643f98eb610141bd8722863b046418e43bd8d161a6417d89930c761c621c5c2ab10bd0d26155885f03660be219cc59303a60922190c6b9181224d218ec37d0c2a127218ac84511fe218419e80ac85e31ad428842e58a7214dc3614097812e221c435828711750b8614a828110850ad619381c48553033452342498d6a0924288404f8a72))))) (q (q (q (ReplayFast.packedGroup 6 0x884567446188c22294261889c883b09cc20e4461899e1182122c02d0489109e2b28426834718840d141dd83ba1dda285c6bf166d0ace32b82b28a03163c4d44113822e044a148c589052113de0a68caa89df19e416c44eb95ca086c55444e796920f5c5a244d78bae135c1f483ef07ae28921dec3bd09ce0fa41f78a0889cf28341fa8b38877b2d3459f83eb142505ce2f58367077a05ca26fcba114860f7c5e044dd8026006c03a44d9807a2952217c28f085d135e26b83d907d62e5a26bca2f07a628ea1dec0231455007600a801d00e90a1e1de829b050e23a220ec0570839134e01b8ccc885f268421784ee89830a1c14d88ea86030c0444442118b12084225ec0110b3512ce43f830110d910e6416830910fd0fe621c831507f212cc483805489671a4c34582c70cf912961f783d7146d1186260884e87f30fe421cc8bd01310fe618a86930d160fe433e83470132025c18685e9017210e405e428b910a0a2c450445d892e159401b8c4e88870b6417382d68873207c10a44278aba155c563441f8ab2157c2b28baa883b162410944198026184a207c5fd0c21102e0b0885e880b16042b385a8879b224419b8852877b220c1458894875300d424287aa8677182419d439d9372097c520825d13710e5617280548417082c4b0883e86870d0c19ac30906690db61b683e707aa2d7a1b6cb7507a62d921abc0ed09250d0e43182ff105107c60f882b884eb116c27a415b82b609d219fc4db18750cf61de8bd2867703b42364339807201c219ac301104d0cae5a08b5307462cea0f8c6a10d3e03940f8431d83be02ec21c80d285c31c6c1d442af81c6043a149c587073909d613a84bc850b02ec20742758976118427c40b1816217dc2f98be28357161c1ca41738b8a0f320b8c6a10d3e055604380850389026620e809900aa013c34581db051e0a540368065012e17ac05c84bf122e12ac515815501a605c4453851d051e0a542f58899112a0df42218bb082e301b40ed86a10d322fcc252808702910556027805500d21442056c0b9012d026602a8099015a0b82098c54b08d902b602a8281015904ae010810e815b134c095809900aa013c349868b11e204c442e833902e202b41ab898e815b02b420f88ea815b0c240e781d709960cec447877d066a1b9c47285ad02aa171c05641718132134c098885d11e2015434588f30baa073c19f84190e6a1cbc293879904ea23ac0b884f7131d05c635384d1184104c6269809911e204ac02a817111e604c4345833d02e6263c0ef877682e70c2422e413189a602644788055026223aa0b8c4d3013223c409580550d1605c40ef85d509ba05cc47583430d4e072420c872f0f3231fc28c84df11d905ce353817282e3134c04c88f111de0c24099414d8356109a095c099050a0152056c6a10d3e090405a87530389026602a82af009e026405683390bea015438c84d3013202b402a86b3061204aa098c3090d6603ca095c28f114203cc363885281e70cf407984d90261026602a8719009e015426980ad013212fc3458b37029a0c240e7828f0bd217ac34c84ab116622644aa89b114561d8c0958731114e1dac18e414d80aa134c1478309039e22cc45089550ec61cbc3cc840b04e90266056804f080a134c02a868b0e4e0c241498823039e106439787990e6a1bcc39887af067e0cac40d84f7014e201c26e809902e217540a68a4b09be2072195c6b30c1a122c19588070d0607643dc8668815b134c056805506930a3c4564315809e0ce20b9c60d02e502b60568055055f134c1b640ad80aa1c64269841d01720d2428585eb00aa1a7c15780ad06290abe285828f088502b6027841d097e01542558a2b0692134c25980b90d320abc056898103ae01d401c80d2815b0a3c28080ac89670d24285898c883b1c2c02a434980aa134c1a4836d851e20ca1a4c0550e32074426982970966142c2f58055009e1a4c34f868b00d60db44cc80ab0a361074189870109d6135c1a4880c883b013c02a851b00d602ac35885eb0d320abc19c84eb1212107408884e68a3701ac288c0ab019a0ce44834501867a214a275c28f08362262270cc9117c10ace1a282b30d09135e02a804f04c6096c19c8a9a89a70a5402a44b380aa013c14b84bf145612ae14a828f0fc9127e2c085a8893700741cc435789d60d2c3404131839204c41ab448b81e6073c1a084db0ec604c639887350dce1bcc098445d89a6223a213c1bb01a5015602a8096883f1a4c34584ed0cf510162de85da85e705541a282ab065905be0f581ef05e504c60b7813087f31a4c34588be86db16042d343398b7a1772195c6a70c1a18c2171c017004a02a215bcb5518562cea095c45d0942127c0958398853f0da41b2849e84170c2465e41458fe21fcc2a740558bd2013c345869900aa0e7c2d4820b0cbe01542f5820b119e0e7c0a2804f053e235c1be85e9072a16a426b420b853617a402a839f0bd6051414f8395009e16a4195820a853f17a42f5869912ba318a0e6c03d0155068e15782f4828b013c2f48055073e16a414b81a3054620f443e8305039e17ac46788df098a1acc19c88d7028a07344604145873e12fc3fd81451455092601c807483470a6c02785e900aa0e7c2d482a30345082e2f3804f176a17c42ee8bb683471adc027848b12b617a402a839f0b52) (ReplayFast.packedGroup 6 0x2c4eb804b0d9a24a2025c95113b6020c07b804b1311044e62a8962809700dc15286fd17ee012c4b3895707be26b466c858112c503de025896713b600dc2b2800b13ae255c0de81c1035e06dc62a896304a207e437e870d01ee12144a282c90aaa0b7410d86d90012046a07bc00b13ae15944ed804b12ce00dc62a896304a207e438283f3139e19e4381878b0dbe1bf403e85ff06b6255c0f189190ab20f7c30889ad0d4e170405189d319a615ec263862b059214bc4a285b70b72035c24380f70f12059c089819c8147159c2ec408392a2002c4eb836b125207dc0418989045a06244e783db1359020e00589d706a616bc4b1804b12ce17fc01b8565049e143c18b86fd0e0608bc5fb878b137e020c4d685c10a5a332c1fd8ce3139d012e66089bf13b617f423c836b009600dc2b2800b13ae1a3c34e80a319ca0afc161853d0c7a262413384d30ab20e7c3758cd2814733044df89db08f20dac02585650016275c0de81c10d1e06bc0db83510d3a251406c85cf1312315415d89630aaa050c31e82510415002e4ed834f06a6081409889890146254401b8163090a251423c89bf1982259c2ae89570b6a094c0fc86fd17ee1c3410186d9001609bc11a420392ae06f40e081af036e0b7416485548263028c4a8803702c611e44df8cc112ce17fc2ae85cd06b6255c0f18697069e1a3c1a983330cca111433e86fd0e1a0f744d68cd912c616d418b81310a5e080c47340a382c611e44df8cc112ce12144a2847f139e17344ab81bd0d2e070434781af036e0b3433e898907ea24a465a818b12c60b2c18b855505ba028a0b1c34f06a6058c102c96319ae0f744d641e78e1a078c2ff80d70a5e13fc10286d882c7058c1fa83e907ba0fc449489b5135a273c020808b031630620b1c3f5128a16d42ae836b06b6255c49481f70096010c4b385ff01ae0f741f88483135a26fc0f386db090e058c5a841e783c61c343b0852f054e079c1198cb30afe15f418d8c470b8e1efa241c5ff008616d42ae835b12ae078c1f483dd07e226d44d689cf011612bc1e58407134615fc29786db090e058c05443fb88f211fc4df84af139d0eb6283861e86f312543d28492854b158c3c1429f880e0eb425e41d98076161a0bfcabf09062b120b7c0b905ee2ffc0e285e912d904c62ff83170549036e06d82a6822b04541f583f517a904565d583ef1735038e1f583df135502b628b81150316140c0ec84e30a3a1a2434785d701c602b208ac4e30a2e13a40ec851d0d12175c056829f0d1e30fc281817f026205340c7811503de0b5a098c5df02de0a7c25084a300b204c40e288c5016a031c179c3cb09ad05fe61f81d90a2e13a42eb80ad09c61474344816f0a061a3c14f81e9022a177c2f184d6822b031c04e817f0f6e0452098c0eb0262319a071c17b029a1284071854b0b59038e14f84a1038a038c64d42318aba155c2b08be882df30dc1bc83af0a6a0fea056cc3f0bbe02b204dc02f03f21b5c04d40f5979e0fac52240ad8a9a175c0ec851d0d1e1a2c34386890a2e138c07a8503015a0ebc1b2806700da0bcc17d877302de319c11883c9018e02745fd423186ca2f445d283d307d62f145238231013a04a42cd42f3875e0ecc1b2806d0ba22f445d28b5507a60fac1898bc5148e0bcc11885a718e614022e8c06d0792031c04e818f02fe07142e88b49012e0c4c174827c8ba30fa45d18b3b16c617bc18982630fee04a21e4c6d507de0fa45144231846214ec1e445a780c6031c13f8096815b076428e868b0a2e138c07a84e90a9a140c34785d7017602b41dd85d106c614c429985390792169c252c5db094a2ee41f28a3c8bb72f4452383d91789169e0338c67018e02740e28129165e17d2056c0ad013a31a2056c4e70b4e02ec1e580ac8b4f14fc29b85a689cf150429c85a6815b019c63384e7015a0712273c06d02520c4c3b984e716a915362eb81d90a3a1a3c34585170a06176c063809d02fe1edc0e28249023a04842f2854d0beb09f404b45e58a4e025a2a3c5470a7217622edc1d909c6176c2f1c31d18d20f2a2edc517187e177c2748c3709ad175e0ec809f0f02025a2eacc070c8515c663381908a3f15ec2ce443f809215c208dc26f02350ac62818509087d081e2b182b1081d046e03e811b0a42147c1038234823707d408d86fd0a4a2fdc11a411b823607d22e9c5010182008a2e3c76f0ed1164601c8590878f171c2a783c70975174665683ba8b8f195432c854e8827158c23a8667081d02ee05d84128257004409545c5813a075c06945bf80b20ebc03a44e389c6145a0c4c041031116ee02c83ba8b5b12245ab459b819623122c8c08b00550ce604381550dca032c19c4589811200aa2b8c57106e9161e071802a831306245a842a78c0a0a9a2c0c261062e09bc51a432183a60c822b5c03d00ae01ca253c3510c3a1a8a031c093094d008e031856a802b005401180a48aef28a451883a3148915ae2c783988ad30c9464045598ac632c225ec56d097a0dd2233c32d01de196c32b84668aab25f44bc81c48aa30c44085452b861e31121bbc57106ed06ae3de827d0bd606aa293cca50056306c02b827c843308641118ad48937150424d451b8fd61fb401540fb80b201ca07ac6bf0a39000e07d800301e914462c183b30b51133e2b3853b0b7e18d42d344c38452)) (q (ReplayFast.packedGroup 6 0x2ca433280350bfe30a43084165833a15742ad8164833b08c45d54195876204dc1d7822115ca2bbc1f48af883130f5c5ca41638c3a0be20adc1630312056c5298af7059608a4569418982c606245738a530596130a0c4c2211745058e0b1816595d608845d6416395f6056e10f822102b62f942428a6482b70b2c5a9413789b204da09ec15b09e904de1d9849c811b170c04640158ac2309a001c00302ca04dc1d883b3073e00540358b53000202ac54b8163044a04f40c441918692236a00ac00302ca0ec402c83651692058c1e98713002a16445a2418996920fa45aa416396920fac507412786ca0e4c09384a108ca153a09ecb530aca00dc09e86ff0f1e0d942ce8b49000215ec1e98ad3168a07ac321808b0b8204a41b281eb0b1e058c321418382da29ac1108a9882db089410c416b81ea0fa45a5822115a103d65ac822115ad035e48f80a8800705941d883b3000603d43178a4907d60cf2001c35502ca000c111813702d601b43f080d682d7000c11181371325035e1d8805906ca1c4c2c8816b08a6035a0b5c5df02d62ee41f48bc482d70f4c1ee8bd081af2dec1e98b7281ab035c06a4167979e147c57740038006059c3178ac482cf059431783b107660cf41f484d917cd035e1e983df147903565dc83eb146d000e0b2813707620ebc1d9839f00b20d9406b81ef179e2b0401e82c1058a2f945c18a650ac21214001830301aa03d41e985911785035607682ad092623ea001c035108e000c06a81690056291404583d31785035e1d98b2b02ca0ecc1cf835502ce2f942b085ff14ca00d424280d7184e0dbc18188c882cf2b041668b8282cb0ebc1d98ba3075e059459d408d924e08fc046827c82cb0ebc3178ba682c7068c2a74141923e149a09bc3b10766058c19e839f07660ebc1d88163026e02c42fb8ba30d9a03d209bc0b1028204c409b833d0bee2e8c2b2803707ce0f4c09e8bdf17861c142e08ccb0e822f6c1b7847917c904de09b833c82c72d242fb8b5282832ae42fb8ac0826f17dc52283eb174504c611482231581046e08c81371941044e05c827c81f3170c44b40f7824225b2001ca27000502562ea8b908107071417a80d1028201da03ec3cf0096148a028c4070045012e03187c50795011e01d80570ee21f0403a8c110b5500b630e852a8017255c0de81c1035e06dc0258967198226fc00589cf005a26240238945058a0afc4a8855513b6086c20985630f521c1c02881f2808f00b44c4800b139e012c4b38cc1137e1a5c34781af036e03c40b68477032a276c33f84910de100b60db804b12ce330434b800b0972273c0d7868f0a3226fc4ab81bd03821a7416082c3057625444ed89450aaa18f42b1803308ea036410d820702d613c426484d50612244a005c04b12ce33044df8957037a07040d781b713b617f4005898905820b0c15d8951128a15542b1803308fa036410d813d02d61c0c3c58cb68017276c0258967198226fc005899b037a070434781af036e0d4434e802d0106275c3328047128a01f44a882bd196a155431e814312c6095c105407d8bfa11f403e4083805a002c4cd804b12ce33044df89db0bfa246c4c28c1d128a258c23880d901062544019807d0a1e1c1436f834101f1020e0258967037a07040d781b7010500b619989db0096259c66089bf0016266c0de81c10d1e06bc0db83510d3a24a407b89d7123625140c8802d02d212b40b28703054a254415e809481ef276c0258967198226fc005899b048a2514023cce50a6a011a04ac5550c7a050c1a14083857a03da03ec5630066184465787148097012c4a8800b12f6266a025c34f06a6012c4b18c5519ae32d44eb89ad07ca24a2025c04b131201444ab834f06a60c5c13788b680a309a4127811313ad012e4ab81bd038206bc0db804b12a20144164855505ba086c04189d700fa09ac129821d1251020e025895112ae06bc0db81bd03820144164855504360b7403e8c55048e258a03ec35110d90146005899b010624a408d89d70ada01441ae835f134626b42e085e1053e19e44da83ed139d014604189290096254408d89d718aa258c128807d0016266c2b6894501ae00cc4ab81e3007e276c39c86fd09fe014404a89a28237020c494804b12a225140198957069e0d4c602855f0dfa046c4b18cd7047e08f44d685b100f60d7c0f389da8237012c4a880831252255c1378716812b0ebc1ba40838016266c022894501ae012c4a88033069e020c4ed85ff0e72158c37e87050e061b7c3c5809513ae3074116847119a2331c07c40958bfe32d44b1800b133601144ab81830b6a273c0c78b51015226b403d835f03cd020e65a89630096091c4a8404b8016266c4ab81bd03821a3c0d781b706a21a7416682c713b625142aa81430c7a17fc06b82dd0db21c3410587a3009624a465a8963049a275c60e8471098e1bbc4e9404b8496258c62a826513ad002e0de81c10d1e06bc0db83510d3a002c4eb804b18aa258c041811b012a0b1c2aa81430c7a092c10540958262259c08d89450106025400589d718aa258c1a781af036e26240c8825502d20c5c42a413182362514041809500960dac0de834f03821a3c0d781b706a21a7466082bd0582276c2498a630aaa050c31e89890322219c0b483348237012c1668989037a07040d781b7059603de1aa85548107) (q (ReplayFast.packedGroup 6 0xcb433c848c80071404321802701d6022c04c8c31006201642c7863703d60ec41d783650b66104404a8c1508be076424481650472000c161885b06da2df45b083f3143103ae2ef80068063009c00385010c8601642c78637042e0ec41d780310bbe04d40458099186203ac07686a30c4e1044049837881db19bc24a40eb8ce61252045c61d193d00c6013800709b2190c03583b107660164018808b0c3a02c635d8640811701641d983b1000e01ac26c802700621404321858f0c6e07ac1b280991862022c015892702b20e2a045c6430a02163c11c8093011e31cc2088095182a0cec32884ef097500c6321850103d60d941048099186200c460a8c0701da00ac11c834d05b100c6618858f0c6e0d945c8841118e6024c12c82d4804f001c28081350172190c03680590b1e18dc10b83b1075e0ecc1bd82fb0dba25c41758027004203d4618892702b207140e381df03ae03ac208808b01de111c1c5837908ce0ccc2b486a30d4a02c4018828f10622144079889e82071204112817f149d00c614789350e621cd444786e70de620ac646803103422134454833f113502c608d888f099620ac01888d081170084280864305d603d46188927061a056436e82fb06f6217c08182c9065a196c04580b1051e0a544aa81148117022c14d88d702e2051a075c027000e0ecc07541358b7a170c61840eb8042190c60380eb05d6140407a81339862249c1c585de8237215c41d88dd0916234a08ac28f08c2223a013c64305d6140403580590b1e18dc0f583b107660d9401580f51862024c2088643180e14041b2805900d607ac01582eb0b1e25c417d80b900da18dc10b83b1186208ac11c815b03be075c01380b1051e0a541e689350d7220cc44888530e5a2e740a5872511420c7c22d864b115502c61478295115901e654f825d1435009e1c882fb00f2009a045c87b109604cc44040798d6e0a6c416887b10e621bc4258b9d08460cdc43a832108b601e2013c87d107a231c42c88db066e052c32787c711aa1cb422d872518922362003c3b1075e01641b28027012e045414b806b000e025c14b80b90162025c14b8137017201b408a835301160bec02c837b0b1e2cbc31b830d107a062446f81cf01ce1acc08d81df03ae235c46d885908be2e7446a4007800e00ac2c7863700aa30c448f8093026a10420c4c097052e04dc05c806d022a022c17d837b016220f42c78b2f039e301c18688d702e3046c46f410f805617140874127806610b208ac09706a6022c0138115076201641b2870b00d602e4058858f12e2049c2f58c7317f21f14049802b02b2166c4834127812e1c2c05c80b10b1e022c4b8806b004e04541d883af00b20d94093802b031230c417280cb02e1063611d85e71861049e04b870b017202c404a80590b1e18dc1a9811501ce032c48340b1812e009c02c800718ee09f434c82930bce013c093408b834604541d883b3011606b4001818c81170ec41d980b10346022a0d6c9650446205a013c1eb004e001a0d1c3b30411067620f8427155a154c555419581fe050a0b9c1df01a5045609b8115000605cc458818d851e237a0b9c3b30412045608a829682d731dc3c84115812e0ecc08a864305d605ac07a8c3082d70ec404b81150b1e25c40b586dd007a0ebc02c841d058e02ac29989330b1e18dc09a8b91082231cc049832d0cb60f3a09ac39102331e4426b4031823204d4018849882d701642c7863701720d4c01e81e907620d940658155038a00ac0b3c0eb02b231cc04a415b81ce05940694115812e02e41d9827d0d3203d634586390131022e00188b0800f001c04581150aae03d41d883b3073e02c40ad8bd11572059c12f80370631056e1d983b10162001c04581150aae03d41cf83e915862be401b857b0b3a056c3c98a470e0e059420481f4800f04540b583e907622bbc045816b0be204542ab80f5073e15ec2ce878d17ee2fb400381728313059404984d682e70ec41d78b1902ca0f22003c24d000d05ae1d88bd106ca01640f4811507d6291c2c883d31789056e0c68c611259045608a83af1749045604583b301ea0ebc2f8811502b60994126826302d6204c58382c704122c04458416b875e28a40b2c1ed00b20d9401c858882b704541d883af02b607b40b58aa702ca0f5c552416b82b607b41d883af00b20d9401e802b1732024c1eb8b9282b703d404585f102b6154c1cf857b0b3a1e345fb8bed000e0ebc589400784de16d447a8007046905961d783b1154e01641b285910bd9056e1d78ae4822b097c04585f10aa603d41d7839f03e61bfc3c7859d0af62b92045c3b1075e0ecc08a83af07660ec402c83650072022c01581ed02ca09e413b84bf0d1606b428e815b17362eac2f987cf086220120adc54b0a7205cc0ad416582ca2f8c1f48bce82cb07b45cd8ae717562c542f9826f0ff9056e0b2815b07a62f220b2c16b17a9022e045816517aa2e6c0b5c3dd17750596045815b17c504de1d983b10161045608a8a4d022a04dc51f415b87d2062209bc11507d228b207ac3b3093a04dc1d783b3073e056c0ca816502d62eac57e821f01ea0b2c16382bd14d22fa45c38b2d006a07fa0b5c3af076606541d88ba302d60fa45eb416b87660ebc1d8813702b606545d18165073e06740b5821f07d22bc20cec2cb058e0af41f48b7f14c2) (ReplayFast.packedGroup 6 0x2e4c1b28b8d01b60284514802f001a1484292852903f21bf45f7876108b200241df838e801b0d8c55480710066011c0508a29005e01fc0f08369173e0d9c5c98365171a00a41ac800d08a22e9c2b181f90dfa1d3c297837f0789028601280170141036e038804700fe0d8c554803303c20da45cf836717260d945c6802906b20e0c1be83850896112406d83c50e1e1b4c056c563174d01fe1b183671726009400b807f0159036e1b18367172600941ac80170a420364056c0a11451011e0a38032801b0784023838106fa003427f87650dfa02b2023c1e1078a011c3aa8751070a1c1c5f880ad84021162023c00d0eaa0f12019c363174e0da41b18b9f015a0a84554836717260d945c68029073e14dc1ac853f0ac600cc52e80ef1676036c0f9822709d6011c5d140db86d20d8c5cf8605054214dc29f86fd0e061c343c580db098e0b745d1804715c903be1cf801f002e04fc03a40d983c20362056c36306b200a41b28b8d06ce2e4c1b48b9f15522c9c5d3803314ba0e7c05640d9805e01fc62e40ad86d20d8c5cf85fd0ac60afc59d80ad0c1e1ea4383822303e502b61b186290c5e16945d140338bfa158c0f080330e72036437e87070ec2115422b8383070a1bdc1e184fe80e30d8c1b38369025a03ec096836900e211cc23f8bdc80e304b41b3836900e20f6c5df4071805204b4012836506ce01c45d783a117720fcc2128a3680e300a4056812d073e007c00b8071095203bc1b48363029502b6096836306ce0da405680fb97262e7c254815b091a03be1b383690ffe040c25b80ef096a200c0d486870a3203ea0adc36906c62e7c23a8ba6815b0d8c1b380ad07b60f9c0668bb8829704342474145873e14dc29f83110b5504b6014839f06c60d941b38ba117660e845e6812d019a02b2096c01f002e01ca079cc8702b62e4c1f28a28815b137c0b28b9307c628a2014c1710052007c012801706ca0d9c28d816d077202b455a8aaf15720ffc3f780f3025a1fa43e6828d0ff502b60128029003e005c28d85490a6e151429f836706d211740a580d5014a0b8c09680ad0fde051420d8bcd1796062c23d8a5e82db0094014801f002e146c0b8836306ca0d9c1dd816d175e10941ef8a3082b70f740ad416d804a00a400f80170a360d8c1b283bb02e205b42b2817e82db0d9c55a8025084a05b20bfc0250052007c00b851b06c60d941dd8367092e1bfc3c784250802089429b854506c60d9c2bc859d0be2177464341718052007c0128363002e2aa428d805502e20ee45d182250fb505c61b1836717260d945c68b99081a0ffc3f7416d87be27d20b2c3db07e628da0adc3f5146d052e1b3836907b611cc5df414786c60da409bca63174e299c23d8bdc825b0d941b384370509046e1a28c50822b0d14121410f85d60852081c36706d21c7207dc0fb09b6135440040fb8fa613343ea40f38bd60d941b380c1082903be0ab84b681d703045fe4083861e300203ec1e505b101660ea843480a318b422040238f7a31dc1cb40038006008c08585830736025c4048c770f8203043e285eb0a2201442998243061a0692028c38906ca00444c5810301f5008e02c8003012e043c03b80b901ea190c08a830d0dba03cc1248023063a1f1414881ab00ea00ec4c580eb00a20e241bd8083080e01f4502893303360e2c3604083825a01dc18e87c50172262c1a985b30106110c19180ee822b000c04b810f00ee02e40d5805901ea190c09680f300461f141488075007e00ec4c5824901d60d4c1c481a50486249c6398a050b92034435188c5088608dc0c086770699043e001809707120d940878c7701821f142f587bd0c86040c14b410f8006025c02c802301ea02e414b40ef924e241c43880ef10f5040e096810f180d03ae1c4805906ca00f407d8075017206ac09180f501d6008a07acc77122e09f2075c7c50bd6190c08780f30941014624e80f50206014414d80030712025c1a980230c8603cc3ba807700b2092418e8075007e0a441bd857311721a8c352819103a6241c46588df01d6105c499838b18e501460818003093a03d403b8059049201d401f803b1316025c3de8643025a03cc011831d0522163c2e98353071201641b2811b038a034c0288115046e06042214115822a08da08dc4a1063a07ac0d480d103ae2fe403e811508c615cc1e341038bbe0a6c04b849d0006190c079802301ea01dc02c8249063a01d401f803b05220d4c1c4837b0eea046c24a810310922434482890f039e1ac421480ea823719cc33786a2822b09d427c410f86a6076c03481c501ce023c29340f5800612743de8643025a03cc250809700461f142e981eb06a60e2402c836501ea076c14b40f5838a023c0ec830b028503be43e887f105a10cc0e880ee81e7162c313839a81df1ad42c982e081db144c11b40eb8b320b8204ac16d132a060a001c0970766025400182970172037e151827c812b000c045c097052e0264089403184e23194493400380060a5a013c2ed0569000e1b28059076207ac10b858f0c6e01ac32185010172000c003cc6703ae0714069809d0251000e0038501017201ac036805903d60ec41b280310006043c15780e101be0254639885f0bbd000e01880270c86140403581eb000e0ec41d7805906ca03ac04580991862000c0498a0516a2076412c86531266)))) (q (q (ReplayFast.packedGroup 6 0x3ba0d0c6250c42028a0c8c26d00660d4c11c8323031702b402e418983ca28120b1c57704ba2b0455483a3155d0526191808f124d045e1a9803d0ad6303439480ab0172083407b81710a66013c5ff808f048605640a2401b807a02ac027814904fa006c3e1410f86a602b40b840438bce03bc1598242804f221c01380430e1602e413e804f039903e63c880f28087010c38540798b1a043a021c043004e07342988c42808701e40138043022e286c1328b848087010c05c81fd12ae01c407c4079910e01e41308263004e0aa408bc56f014901e6443807904c2098c05c8117148205cc0018c75085d045e05c81fd12ae009c038804301f3303406581cd0a66013c48f81451862035444b80cf82b2017203cc4d9004d014e10a814101aa0172020c01b0289009e0138079110e033c0208052819f01e44438315123e0cbc48f8039028a0d4c0658c3101f200c40ac80e5163e177a022c0cf0089010605c81350081033e09a8162804f009c0c48a9e804f097c12d8b850322170c443818b0172010401380790322221c0c5827301120d4c03880390196015c1248145015a00c2013c887031602e40c885c3004e010621d827c804f064403c80f9110e062c05c85c306a606842ef80cf0bba14c402081b312da009c58f40418112221c1a9811700ba02a4193804105ad068604480f904e602e41a980710072032c050815900620354072896d163e24720c5c07903160642052c1350bb9011602280a48323091c12d8b0a831f076c069418b80720b7a0c4c263158501e61d58078830f02b41c64183835e0704069418187f20d320bfc1d500ca047c02e80b5018e040c0c9417786a2048402e417183b602e402e416f821a0b64377820880c3048c0a1405f80be016c02e4015802a0182018c0150061016600a8058804f00540134005802a00120b6c01502dd05a600a833882ab00540aa415b802a133a0a7c015094d049e00a86e4822f005421a40fb802a03ea073c01501cd03c600a87b681bb005448040c5802a1c02059c01501b9029e00a86a280bb00540e2404d802a01741cc4035819a1bea00ac127002a0fac0b64015802a049c1cf89b7056224ac0268921002a14241cf81b9038606fc0d880350aaa14141e583111315013600a812706d61424283839f072e269406289d5122a26da01ac127002a0e7c4db836b0a12141c1cb89a5018a2754346869b05f60ff200ac169136e0ec41dc89a513aa00544e0804d006a2772026c15b13a2251c059892b019a062c0534035824e11e42ab84fb0e861cfc370878b01e100560b489b7077227541d889a5024e056c4e885030a0e141422384690e1227744a38969006a121427d80150bfe1cec3a1873f07521c34370878b0c5e013449f84871912045c0e4814f122103c60938485006a03c41b5815b13a2140c28284471816103c24984f2802b049c38489dd002a25a20b4c5030a12180a0b2c0571881049e4ce8165136e05a40b881270d9a254a093c15b13a2267401f8169076e27541b0856d06ea0e7c48d8127128d05c60b8892a82d326740b289d9136e0f5c4d781a707de24aa0b2c5030a12059204dc16904ce026a0b8c5050a120fbc1ec89d910d226ba0b6c92b0a0a14241e9866282d70c1c47e415f8a8614d42ee415b82b626bc1ed899d02b626bc281850902be05961da843c82b722d40ad41638ada17720afc3d5136d056e28285090d9227641fb892a80c300e463640478066011c1468060806f07bc0f58036802f075461e8109002d018614187f680bb018402e41538b461684051414b8126172c120400786163002002c005000d05260028c78828f00142b84145800a149a0a0c00518cd04b6002815e825300140a4411f800a054a082c0051935040e00281048203001408040fb800a1452077c0051455036e002871081b300140fd40d5800a04a2056c005023d00ae002802a814700142a740a1800a01ac0a080d2810f181c258846e80ff09cc1ca407583de07ac0b140738c361dd2024c04906ed013627e804c80e301c4140803280e324c401940378fa22ea43ee4033806600dc25f80478f9e0a543e54037806e0a743f04037806612fc14d82990f9d00ce3f382950ff900be2a382e48053021c069402582d60bda00fc6bd03b9005e0d981428013076c3c040058956304c0148009000a00941cf801f002e0d940398033005e2d0450783a1030d00ce1b183650aee0334006402f802e0e7c00f814500e90096014839f003e005c03a8029001200941d1800506ce00bc5e1814516890096004836506ce0f7c5d7400d88420e841d38bb4800b0d54002800900e200a4012801706ca0d9c1b48bbf175e2ad45b983a10746088c5dc8bc3001a00cc2a2836306ce011a019c0370cba2f1c23c8206800b0d54004803307be00240388029000a19e41ee8365176e0e84012801717a200345234005801200a400f8365000900ce1aa800900e200a400f8365005e00cc002cb6d14360e841d18b7b000a2e0a019c0250a8a0d8c00b836506ce00cc0068577008f028c0794033804a005c1b3817701a900be1ef8008801b063c60c400980520d641b1836506ce0da45c68b93173e2aa40198009089a113c0068a29008e0f04017404786c602b2017c02f03c203640fc8387192d003602380a100e10026023807106c62aa41b48b9f06ce) (ReplayFast.packedGroup 6 0x1aec0a2800f022630c401d81510081012e00080770172009c18680bb0006008426e898b00aa05d407180af028a003c0898c3101a200ec03c8b2f0a76090c40c804b0d7e0544062404b882e0d4c17d843d01ee105402581610336017435283790222064c48480df0b2e0202013c0bb000600044c5801d00ee042c013857307f2038c0458313012e003c6188ca905ce083406c80a70d7a10f407981410816012a013c097000201dc18980bb131602e41a9800300aa038c045800f186203443b882eb05d2110c02e8151004e014405385cb01d902ee05d830d000201dc2ef83f9012e01dc0898149186102ee26c800100ee262c1898055012e022c05d8c31026a1dc40138442817701540998096815f00840574031880a0242000c031000203740b783b9012202ea07cc09701f230c2071c055012e01ac61840dd800200c4010829701ba032421b802100aa025c08a81cb17fd037608a83bc80d731d408c4001852e008401885df00aa025c09a811319de17742988b2f011a0454000403180d600f4018830d01ba0ee4151818b012e303408940dd80061bbc1dd406b806201ac07183b9054602ee04b829701ba30c2035c06b007600c40a983b9054602ec0c541538062038e0018175077502ee03380c9012e177c13e80790ee901ae018807100060c34673815f165e01ac1dc82a302e101ae1dd815302b61704071403180e2000c02a8097052e022c0078c3106260834174806b06a202ec068843702561e4404780f3006200aa05dc0bb07761ed408c40a780f2107405341418f8a2814075410f8282043a009c011002601540be41a18a7614cc2d4419f98ea1e420ccc5bb00dd05462e4856902a2090a0cbc4c10515006e00d80968327236c41e840311c1063e482829b1125062e008801302fb05141444149965e247435d814882eb015418687c102e30a5c0898096826304c428640f19952015c65380b904f5004e0098b4e810b11c40784019810a00620a3c071028d05b61a98170808f12fc023416986a605b200cc01902d1056e2de815a80ab008402a401180221ec20b9c039085601ba0b7c3c9174a291c1f58bd0822b045421c41638602228a074c0e900b90566038810481bf037c4578831113e122c428415186520b5a021c043092904de00687de82570344064805c8147028c05340f7907604ac09b40b186a2034c00280b080bf03dc0ed805f02e2084a0a4c98b018a194c4934141860a0bf441b4137907204dc2148320827b0c440b7413789a22102095c84106822092073c0e708d9046e0ac8128822f0c1c17e88c2822b0c1c182883e821f20b417f886c81c707dc071899a819f00e412480cf005503fe0388197033200ec0a040f188d604da06fc83105fe222a006c421001a2e341d28ba281ab00fc2df40b38166039c2494099869a0aac1984087815a00ac05981428087021c249402180421c2a013c08f07a1008601080270086221a013c021004e0352027c08f0485010e09a8cee804f221c05c835300e20084013809903ae02740be809f01fe09f417b804f0085026606f88870072019c64a8c3105ee02642f482f10429037e44380b906a601c4010802701e2075c04e817d013e03fc06f827c81ff161402f805281e3221c01080df0072035a06fc04f093d03563778906819f02b406740bf818e032c01c811f013a062a010c021110d02c60aa80a880e7075c0c9405181321b04053402180420a5c61882f70d321a2c3498099018a0c3431d400f8032003a010c26d00660a5c05c802103b601440c7806d136202c40398177011e04a407f800681630a5c05c8353004e1b2c13e808b02e204ec048407380062cbc606853111f2058a028c297004209b401980270112014420c812880a309b4019817d013e043a010c29701720144010827d05e2022a010c021052e02e403981d70162034c02b8c85000603c2028c297017202c4010812b01be00840588297017201cc09586290006075c0698057165e3034642857507c205241cf84370f22014412f819f044a167a058c08900e602c414b80b90236009a058c089052e01cc04f826d0066075c1a980b9004e05f402e80d512da14ec08a4073852e02e401380b1017e1aec08b898b0ad201cc139814f018901ce136803300e609f208bc6bb0172019c15182090c7201e413e40bf852e00840ba8003027a0264045812b017e3214078c0dd1362045c0b140dd886e03e2039c04f00e502c614b80b9004209b40198353004e0d3411c83230162000c09e80d100ba03c464280dd01aa01ac01e814881bb02c401382970172008409580dd058e3034048827c81bb0084058812b000604f4013834d06460d4c14b80d101e2321406e850b0291037601080b1000604f4013834d06460d4c14b80d101e23214192823904da00cc06e814982c626c206ec43700d61e4406e413d852e02e40b98c75085e1e441ce897b09ad04ae04583130ee6303427040dd846e04f401540b1804e0d3411c8150811b187418680b08043009c0a483530bbe0d1c14b85fb07f2008429881a3011900860138347124e004452a8021003228140a486710cf212ec1a586750b8609b4019835307f2023405380dd042a0bbc03c86270342188416a856d08de123409541a381ee05c2077c0030775010606e8214801f003c02040a3875a188c051407380e6)) (q (ReplayFast.packedGroup 6 0x6c0048007017209b4019806d0216076c03480650106003c0098086801f001c036810b03b6020c004826d0066068409d816d00a6013c00e4009803e04e4007806d000e005c034801b03b6002409481050031007e007800702ca01b4085802d002e076c0a1811d003e003c0ed81430376006c069400f8042001a004c11d0329001e0ed801b00ca003c05c8069001209b4019808700da001c09c80198032034a003c00f03b6006c03280b900d200241368033010e001c009c0b9003a034c0c68239112d00460148126801f01b40028c370036004c013400d810a0b52004c06d003600140ed813f02760024185809704da02e40b6803300a6003c008800d00920dc429885330a6a2cbc027827f03e2060416b400982760c2c013826d017205b401980530046006c004802780da0a1a011c05501790046036895d0a6201b41cb895d093614ec29e8011007d008603685508037002c001c1db004e0194034806d0192000c00b8087007a006c2c2808f00bd000e00180c903b600840918bf30e46008a010c06d00d200141b980c9004e076c0188037004200ac0bb4037819200dc093802700d201940ed8071010e023c0374037800a009c03680c9006200d610482d5010a00e4195818e806301a40ed80ab0a6200c40a1800712da00f2018c1db00d201940f48087024e00ae047801a804f04ec095813b0616008e0388076802f150429c85a8802b07ac0f480950fad003e0078014802300140ed812d01cd00160028109002201a400b809d00e2061a00bc011000a04240ed807300da076c002810900220184013801709d210f404b802300950046002801100e2019a008c13b000a042402e81db004e0044499818301a630f446280b509da177c1794011800a04ec06480590616015a002c05d03b60014008835102420554032806900da031c01a810b006207a4059802a806b04841a8830f00ea021a018c005018e004409081db06a20554185802180d201941a881db010e07ac16d81db025e00ec04a803702510046008810d00420014063806d00ca01c40ed813b006202240288055125d00c6002805d019a004c036801d050d009600980950fbd008600281db02860474038801f82520224037401380060032002c1db00b601c400281bb016a02dc0354005800a01a452a801f00b6248a002c05b03b600140908caa800b01a402d8065003e01740ed80210156043416984930a6a050c0098cc10246010c0028096804301b4034801f00e2016c02e81db01860084086813d0286042c0128035015a067454c8a1114ae2cc403d809a803f007c0648046803f00c4022801f00d20d3404b81db02ee06440b44063812a04da022c031008a0d44090812b008d0116022804780b6076c27b404580da01a401881db087a025c023816d02d231dc0568093008900c60d9805b03b632aa012c063004a1314018405b861604ec02d8071027601de029805680e705340a1405d80da10fc02e810d05aa32fc29a81db000e050c08e82b900fa01be00e809680d704040a14067801602fa031c87f098a21c202ec06d00ca0c2c65f8531042a00f202dc16d012d015e01e8055994e2cbc078816d0a76013a029c15d023501461a780ce808b190c075804480971f1403180ea808b1404107821100b61052020c18502f6017201fc12309421a2434886990145005663a8643002900e60b58162806b045c25940318b2e237a00ac5eb018209fa007ca050b65001601f80da80030014000800f0491001600580710002011400240118f8200f2002c03100ce000400880350da2001401e80390f8201040b24005800a00c40338001002a00442d08039013a014c01e400580020014022c0cb02e50016002808a802b06d40638014800b004400080350016139c368803900ae1f040b2806f01720014020c0b9016202a406b81b305d20bb4044869307f2026416840118062004401ec09700aa044a008c0110412000401c805700de03340088045077625ec06380cb195207ac01e8ca701e22cbc02080890a7600ac121803f01520d1416b4045818e032c0668057195200e43218501008a0ba409280910141011628081eb02aa01740b3802a80230044045403b86a200fc63e40118042000401880c70196019c00883b5007225ec04b8055022a247c022803b102e04c443e403b80e200ec1894041818e032c1a980fb003900460008011019a03ba01fc0e501d100f60f5803b85d202c2008c03b00020044212403b800200e40cc403182e60002013c15709ca01ca012c871119a1654465401d81e20bda00dc055004d004e07083568003004c000803f003600741da8729004a025a00ec01b0026000406a8055003a009e61880968037000400d8c85001f025c02a800e803b067c0a5401b894a004c000856d014a025a009c001007e004a000c0010036025c013801d000201dc018803b0226009463b869909ae327421e403b80021ca401d8031003a01dc01380030042262c01e810f056d00f603f8c3100d600f416782ab028203e201ec5690312053c07586bf087900c600080770172009c00e8031026a09f46188cef0bbe02340a44027800200740138021022a0ada013c055131601dc04580970e5204d4618803b00fa090a00ec001004e006e01e8729003a006a013c097004e0c3400084dd131601dc1a9804b07f2) (q (ReplayFast.packedGroup 3 0x5c032800b01a6001c0ed81bb016a040c0a14005800e0014036800b0012033405f8c3703d607a40124009801601b40348065000e00140ed800d001e04e407e800901fe05fc0bc854103d614e40f488c5009a0dc4031400f83b600340058072801b001c08380c9001601a4032800703b6051c007834b0022047c5f981db0192001c0328069028e0d2c008811f02ee01b40028013001a00d40cb864301e9004e606803c802307b40f4802f0029003e0028c528017001c0058071017d002e09d813f000e076c185831110320154045400982b20102003c00b001202e400d81db00d201941368033000e04fc0088086800f) (ReplayFast.packedGroup 1 0x14b80010006255c0fe803c8007001c083800b00da001c001809d013e001400b8186800700140ed800300da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20514 : (runProg 6 (evenMask 217) (s20514,get4 s20514 0) p20514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h84 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s20514 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4660,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,(R Z6931 u122 122),Z934,Z934⟩,Z1998,(R u49 Z2927 49)⟩,⟨⟨(R u1 Z206 1),(R (R Z5207 u84 84) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z7195,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,Z2154,Z3227⟩,⟨⟨Z489,Z5691,Z489,Z489⟩,⟨(R u32 Z1401 32),Z7424,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u63 (R u15 Z2421 15) 63),Z3491⟩,⟨⟨Z707,Z6486,Z707,Z707⟩,⟨Z1772,Z7716,Z1772,Z1772⟩,(R u113 Z2621 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4901 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),(R Z6991 u122 122),(R u24 Z977 24),(R u24 Z977 24)⟩,Z2036,(R u127 Z3057 127)⟩,⟨⟨(R Z294 u86 86),(R (R Z5295 u84 84) u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1235,Z7246,Z1235,Z1235⟩,(R Z2238 u108 108),(R u127 Z3261 127)⟩,⟨⟨(R u79 Z544 79),Z6058,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z7575,Z1478,Z1478⟩,(R u49 Z2510 49),Z3575⟩,⟨⟨(R u15 Z731 15),(R Z6566 u122 122),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1819,(R (R Z7759 u44 44) u108 108),Z1819,Z1819⟩,Z2681,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4951 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),Z7020,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R Z2079 u102 102) u120 120),(R Z3122 u108 108)⟩,⟨⟨(R u79 Z346 79),(R (R Z5349 u86 86) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1319 90),(R (R Z7284 u44 44) u108 108),(R u90 Z1319 90),(R u90 Z1319 90)⟩,Z2349,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u68 Z608 68),Z6142,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u32 Z1516 32),(R (R Z7655 u44 44) u108 108),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2533 113),Z3639⟩,⟨⟨(R u79 Z754 79),(R (R Z6656 u44 44) u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1879 38),(R (R Z7808 u44 44) u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u113 Z2732 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5124 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1090 24),Z7155,(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2116,Z3188⟩,⟨⟨(R u65 Z440 65),(R (R Z5416 u86 86) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1362 u31 31),Z7350,(R Z1362 u31 31),(R Z1362 u31 31)⟩,Z2377,Z3420⟩,⟨⟨(R u79 Z660 79),Z6310,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7690,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2549 49),Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6710 u122 122),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1932 38),(R (R Z7844 u44 44) u108 108),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R (R Z2804 u86 86) u102 102),(R (R Z4242 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4768 u84 84) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,Z6972,Z941,Z941⟩,Z2006,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z226 65),(R Z5240 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z7201 u122 122),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,Z2169,(R u127 Z3249 127)⟩,⟨⟨Z498,Z5833,Z498,Z498⟩,⟨(R u32 Z1413 32),Z7437,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u127 (R u79 Z2447 79) 127),Z3498⟩,⟨⟨Z714,(R (R Z6514 u44 44) u108 108),Z714,Z714⟩,⟨Z1783,(R Z7732 u122 122),Z1783,Z1783⟩,(R u113 Z2633 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4919,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z988 24),(R (R Z6996 u44 44) u108 108),(R u24 Z988 24),(R u24 Z988 24)⟩,(R u38 Z2041 38),Z3071⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5302 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R (R Z7252 u44 44) u108 108),(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2300,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z6082 u44 44) u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z7615,Z1491,Z1491⟩,(R u49 Z2518 49),Z3596⟩,⟨⟨(R u79 Z742 79),Z6596,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1843 u4 4) u44 44),Z7764,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R (R Z2696 u84 84) u120 120),Z3849⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5039 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1078 24),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u24 Z1078 24),(R u24 Z1078 24)⟩,Z2086,(R u63 Z3128 63)⟩,⟨⟨(R u68 Z386 68),(R Z5361 u86 86),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u90 Z1326 90),(R Z7292 u122 122),(R u90 Z1326 90),(R u90 Z1326 90)⟩,Z2358,Z3322⟩,⟨⟨(R u15 Z620 15),Z6162,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1536,(R (R Z7668 u44 44) u108 108),Z1536,Z1536⟩,(R u113 Z2537 113),Z3654⟩,⟨⟨(R u15 Z759 15),Z6666,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),Z7815,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2744 113),Z3886⟩⟩,⟨⟨⟨(R u68 Z178 68),Z5177,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1094,Z7170,Z1094,Z1094⟩,Z2131,Z3200⟩,⟨⟨(R u65 Z449 65),(R Z5470 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z7360,Z1375,Z1375⟩,Z2387,Z3437⟩,⟨⟨Z688,(R (R Z6432 u44 44) u108 108),Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7695,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2570 113),Z3718⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6902,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1936 38),(R Z7852 u122 122),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z2850 127),(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4796 u86 86) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),Z6979,(R Z965 u84 84),(R Z965 u84 84)⟩,Z2027,(R Z2990 u26 26)⟩,⟨⟨(R u65 Z238 65),(R (R Z5255 u84 84) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1195 24),Z7229,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R (R Z2185 u108 108) u122 122),(R u127 Z3253 127)⟩,⟨⟨Z512,Z5853,Z512,Z512⟩,⟨(R u90 Z1436 90),(R Z7443 u122 122),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R Z2479 u44 44),Z3525⟩,⟨⟨Z718,Z6534,Z718,Z718⟩,⟨Z1796,Z7741,Z1796,Z1796⟩,Z2647,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4933 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z7004 u44 44) u108 108),Z1044,Z1044⟩,(R u38 Z2045 38),(R Z3094 u44 44)⟩,⟨⟨(R u15 Z318 15),(R (R Z5310 u84 84) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1267 90),Z7262,(R u90 Z1267 90),(R u90 Z1267 90)⟩,Z2327,(R u63 Z3270 63)⟩,⟨⟨(R Z588 u44 44),Z6110,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,Z7640,Z1499,Z1499⟩,(R u113 Z2525 113),Z3616⟩,⟨⟨(R u79 Z746 79),(R Z6626 u122 122),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1851 68),(R (R Z7777 u44 44) u108 108),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2700,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5069 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,Z7051,Z1082,Z1082⟩,Z2093,(R u127 Z3153 127)⟩,⟨⟨(R u68 Z397 68),(R Z5397 u86 86),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R (R u90 Z1336 90) u122 122),Z7336,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,(R u38 Z2362 38),Z3326⟩,⟨⟨(R u79 Z645 79),(R (R Z6214 u44 44) u108 108),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7678 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2541,Z3666⟩,⟨⟨(R u15 Z765 15),(R (R Z6676 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R Z7825 u44 44) u108 108),Z1923,Z1923⟩,(R u38 Z2767 38),(R Z4054 u84 84)⟩⟩,⟨⟨⟨(R u68 Z189 68),(R (R Z5198 u84 84) u86 86),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1167,(R (R Z7183 u44 44) u108 108),Z1167,Z1167⟩,Z2136,Z3212⟩,⟨⟨Z459,(R Z5506 u120 120),Z459,Z459⟩,⟨Z1388,Z7380,Z1388,Z1388⟩,(R Z2396 u102 102),Z3454⟩,⟨⟨Z695,Z6458,Z695,Z695⟩,⟨(R Z1759 u102 102),Z7705,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2577 113),Z3737⟩,⟨⟨Z864,Z6909,Z864,Z864⟩,(R u38 Z1941 38),(R u24 Z2872 24),(R Z4298 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z971 24),Z6985,(R u24 Z971 24),(R u24 Z971 24)⟩,(R u38 Z2031 38),(R u63 Z3037 63)⟩,⟨⟨(R u38 Z267 38),(R (R Z5289 u84 84) u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z7235,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,(R Z2211 u44 44),(R u127 Z3257 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5935 u44 44) u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,(R (R Z7469 u44 44) u108 108),Z1464,Z1464⟩,(R Z2503 u108 108),Z3559⟩,⟨⟨Z722,Z6546,Z722,Z722⟩,⟨Z1814,(R (R Z7749 u44 44) u108 108),Z1814,Z1814⟩,Z2667,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4942 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1063,Z7012,Z1063,Z1063⟩,Z2065,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u79 Z334 79),(R Z5320 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,(R (R Z7273 u44 44) u108 108),Z1287,Z1287⟩,Z2344,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u68 Z593 68),Z6130,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u32 Z1504 32),Z7645,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2529 113),Z3620⟩,⟨⟨(R u79 Z750 79),Z6640,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1863 68),(R (R Z7798 u44 44) u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u49 Z2718 49),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5085 u86 86) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1086,Z7116,Z1086,Z1086⟩,Z2109,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5409 u86 86) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z7342 u122 122),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,(R u38 Z2366 38),Z3378⟩,⟨⟨(R u79 Z656 79),(R (R Z6276 u44 44) u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z7685,Z1659,Z1659⟩,(R u49 Z2545 49),Z3677⟩,⟨⟨(R u79 Z788 79),(R (R Z6684 u44 44) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1928 38),(R Z7832 u122 122),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R (R Z2800 u102 102) u120 120),(R (R Z4191 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),(R (R Z5203 u84 84) u86 86),(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨(R Z1177 u88 88),Z7190,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2144,Z3223⟩,⟨⟨(R Z484 u26 26),Z5597,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,(R (R Z7390 u44 44) u108 108),Z1393,Z1393⟩,(R Z2400 u102 102),Z3462⟩,⟨⟨Z703,(R (R Z6474 u44 44) u108 108),Z703,Z703⟩,⟨(R Z1763 u102 102),(R Z7711 u122 122),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u49 Z2597 49),Z3758⟩,⟨⟨(R Z889 u26 26),Z6915,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u38 Z1948 38),Z2880,(R (R Z4303 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z6935,Z935,Z935⟩,Z2001,(R u49 Z2930 49)⟩,⟨⟨(R u1 Z213 1),(R Z5212 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1185 24),(R (R Z7197 u44 44) u108 108),(R u24 Z1185 24),(R u24 Z1185 24)⟩,Z2155,(R u63 Z3237 63)⟩,⟨⟨(R u90 Z495 90),Z5764,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1404,(R (R Z7429 u44 44) u108 108),Z1404,Z1404⟩,(R u127 (R u79 Z2437 79) 127),Z3493⟩,⟨⟨Z708,(R Z6490 u122 122),Z708,Z708⟩,⟨Z1773,(R (R Z7724 u44 44) u108 108),Z1773,Z1773⟩,(R u113 Z2623 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4902 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z981 24),Z6992,(R u24 Z981 24),(R u24 Z981 24)⟩,Z2038,(R u127 Z3061 127)⟩,⟨⟨(R Z295 u102 102),(R Z5296 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1247,Z7248,Z1247,Z1247⟩,(R Z2240 u108 108),(R u127 Z3263 127)⟩,⟨⟨(R u79 Z545 79),Z6059,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,Z7578,Z1481,Z1481⟩,(R u49 Z2511 49),Z3579⟩,⟨⟨(R u15 Z732 15),(R (R Z6582 u44 44) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R (R Z7760 u44 44) u108 108),Z1821,Z1821⟩,Z2687,Z3842⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4963 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),(R (R Z7027 u44 44) u108 108),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2080 u102 102) u120 120),(R (R Z3123 u108 108) u122 122)⟩,⟨⟨Z353,(R Z5350 u86 86),Z353,Z353⟩,⟨(R u90 Z1320 90),(R (R Z7285 u44 44) u108 108),(R u90 Z1320 90),(R u90 Z1320 90)⟩,Z2351,Z3317⟩,⟨⟨(R Z614 u108 108),Z6144,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1520,Z7658,Z1520,Z1520⟩,(R u113 Z2534 113),Z3641⟩,⟨⟨(R u79 Z755 79),Z6658,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1891,(R (R Z7809 u44 44) u108 108),Z1891,Z1891⟩,(R u113 Z2733 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5125,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),(R (R Z7158 u44 44) u108 108),(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2121,Z3194⟩,⟨⟨(R u65 Z441 65),Z5436,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1364 u31 31),Z7351,(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2378,Z3432⟩,⟨⟨Z671,(R (R Z6330 u44 44) u108 108),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7692 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2550 49),Z3703⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6712 u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z7846 u44 44) u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z4243 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4769 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,Z6974,Z960,Z960⟩,Z2009,(R Z2961 u122 122)⟩,⟨⟨(R u65 Z227 65),(R Z5243 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z7225,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,Z2180,(R u127 Z3250 127)⟩,⟨⟨Z500,(R Z5835 u120 120),Z500,Z500⟩,⟨(R u90 Z1423 90),(R (R Z7439 u44 44) u108 108),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2454,Z3500⟩,⟨⟨Z715,Z6526,Z715,Z715⟩,⟨Z1786,Z7734,Z1786,Z1786⟩,(R u113 Z2634 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4920,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z6997,Z1023,Z1023⟩,(R u38 Z2042 38),Z3073⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5304 u84 84) u120 120),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),Z7254,(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2318,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z6084 u44 44) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R (R Z7624 u44 44) u108 108),Z1495,Z1495⟩,(R u49 Z2521 49),Z3613⟩,⟨⟨(R u79 Z743 79),Z6602,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1844 u4 4) u44 44),Z7766,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R Z2697 u84 84),Z3854⟩⟩,⟨⟨⟨Z88,(R (R Z5057 u84 84) u86 86),Z88,Z88⟩,⟨(R u24 Z1079 24),Z7032,(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2087,(R u63 Z3140 63)⟩,⟨⟨(R u68 Z390 68),(R (R Z5379 u86 86) u120 120),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u90 Z1328 90),Z7296,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u38 Z2359 38),Z3323⟩,⟨⟨(R u15 Z621 15),Z6164,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1545 90),Z7670,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u113 Z2538 113),Z3656⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z6668,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1919 u102 102),(R (R Z7818 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2745 113),(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z5193 u84 84) u86 86),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1095,Z7176,Z1095,Z1095⟩,Z2133,Z3201⟩,⟨⟨(R u65 Z450 65),(R Z5491 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R Z7361 u122 122),Z1376,Z1376⟩,Z2390,Z3439⟩,⟨⟨Z689,Z6450,Z689,Z689⟩,⟨Z1712,(R Z7696 u122 122),Z1712,Z1712⟩,(R u113 Z2571 113),Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6905,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u38 Z1937 38),(R u127 Z2852 127),(R Z4274 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4810 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z6980,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2028,(R Z2991 u26 26)⟩,⟨⟨(R u65 Z239 65),(R Z5270 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z7230,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,(R (R Z2186 u108 108) u122 122),(R u127 Z3254 127)⟩,⟨⟨(R u15 Z513 15),Z5864,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z7448 u44 44) u108 108),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2494,Z3546⟩,⟨⟨Z719,Z6538,Z719,Z719⟩,⟨Z1799,(R (R Z7743 u44 44) u108 108),Z1799,Z1799⟩,Z2664,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4934 u84 84) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1045,Z7006,Z1045,Z1045⟩,Z2047,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z320 15),(R (R Z5311 u84 84) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),Z7263,(R u90 Z1268 90),(R u90 Z1268 90)⟩,Z2330,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z6118,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1500,Z7641,Z1500,Z1500⟩,(R u113 Z2526 113),Z3617⟩,⟨⟨(R u79 Z747 79),Z6630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1854 68),(R (R Z7787 u44 44) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u49 Z2706 49),Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5070 u84 84) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1083,(R (R Z7063 u44 44) u108 108),Z1083,Z1083⟩,Z2096,(R u127 Z3154 127)⟩,⟨⟨(R Z403 u88 88),(R Z5399 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z7338 u44 44) u108 108),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,(R u38 Z2363 38),Z3327⟩,⟨⟨(R u79 Z646 79),(R (R Z6216 u44 44) u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7679 u44 44) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2542 49),Z3668⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z6678 u44 44) u108 108),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1925 38),(R (R (R Z7826 u44 44) u108 108) u122 122),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u38 Z2769 38),Z4164⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z5200 u84 84) u86 86),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1168,Z7185,Z1168,Z1168⟩,Z2141,Z3217⟩,⟨⟨Z472,(R Z5507 u120 120),Z472,Z472⟩,⟨Z1389,Z7381,Z1389,Z1389⟩,Z2397,Z3456⟩,⟨⟨Z696,Z6462,Z696,Z696⟩,⟨(R Z1760 u102 102),(R (R Z7707 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2593 u122 122),Z3739⟩,⟨⟨(R Z886 u26 26),Z6910,(R Z886 u26 26),(R Z886 u26 26)⟩,(R u38 Z1942 38),(R u24 Z2875 24),(R Z4300 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4886 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R (R Z6987 u44 44) u108 108),Z972,Z972⟩,(R u38 Z2032 38),(R u127 Z3045 127)⟩,⟨⟨Z268,(R Z5292 u84 84),Z268,Z268⟩,⟨(R u32 (R u24 Z1200 24) 32),Z7236,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,(R Z2212 u44 44),(R u127 Z3258 127)⟩,⟨⟨(R u15 Z531 15),Z6030,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,Z7472,Z1465,Z1465⟩,Z2504,Z3560⟩,⟨⟨Z723,(R (R Z6550 u44 44) u108 108),Z723,Z723⟩,⟨Z1815,Z7751,Z1815,Z1815⟩,Z2669,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4948 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1065,Z7014,Z1065,Z1065⟩,Z2074,(R Z3119 u122 122)⟩,⟨⟨(R u79 Z335 79),(R (R Z5324 u86 86) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1315 90),Z7275,(R u90 Z1315 90),(R u90 Z1315 90)⟩,Z2345,(R u127 Z3291 127)⟩,⟨⟨(R u68 Z599 68),Z6134,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1510,(R (R Z7647 u44 44) u108 108),Z1510,Z1510⟩,(R u113 Z2530 113),Z3632⟩,⟨⟨(R u79 Z751 79),Z6648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1865 u108 108),Z7800,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2719 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5086 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1087 24),Z7126,(R u24 Z1087 24),(R u24 Z1087 24)⟩,Z2110,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5412 u86 86) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z7343,Z1341,Z1341⟩,Z2367,Z3412⟩,⟨⟨(R u79 Z657 79),Z6298,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7686 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2546 49),Z3680⟩,⟨⟨(R u79 Z789 79),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1929 38),(R (R Z7834 u44 44) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R (R Z2801 u86 86) u120 120),(R (R Z4192 u84 84) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5204 u84 84) u86 86),Z194,Z194⟩,⟨(R Z1179 u88 88),Z7191,(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2145,(R Z3224 u122 122)⟩,⟨⟨(R Z485 u26 26),(R Z5635 u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1394,(R (R (R Z7391 u44 44) u108 108) u122 122),Z1394,Z1394⟩,(R u63 (R u15 Z2411 15) 63),Z3467⟩,⟨⟨Z704,(R (R Z6475 u44 44) u108 108),Z704,Z704⟩,⟨Z1765,(R (R Z7713 u44 44) u108 108),Z1765,Z1765⟩,(R u49 Z2598 49),Z3759⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z6916 u122 122),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u38 Z1950 38),Z2912,(R (R Z4304 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4710 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z6944,Z937,Z937⟩,Z2002,(R u49 Z2932 49)⟩,⟨⟨(R u65 Z221 65),(R Z5215 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1186 24),Z7199,(R u24 Z1186 24),(R u24 Z1186 24)⟩,Z2156,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z496,(R Z5771 u120 120),Z496,Z496⟩,⟨(R u32 Z1411 32),Z7432,(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u127 (R u79 Z2443 79) 127),Z3495⟩,⟨⟨Z710,Z6494,Z710,Z710⟩,⟨Z1774,(R (R Z7725 u44 44) u108 108),Z1774,Z1774⟩,(R u113 Z2624 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4905 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z983 24),Z6993,(R u24 Z983 24),(R u24 Z983 24)⟩,Z2039,(R u127 Z3062 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5297 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1257 u26 26),Z7249,(R Z1257 u26 26),(R Z1257 u26 26)⟩,Z2241,Z3264⟩,⟨⟨(R u79 Z550 79),Z6062,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z7586,Z1482,Z1482⟩,(R u49 Z2514 49),Z3589⟩,⟨⟨(R u15 Z735 15),(R (R Z6584 u44 44) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1824,(R (R Z7761 u44 44) u108 108),Z1824,Z1824⟩,(R Z2694 u120 120),Z3847⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4988 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R (R Z7028 u44 44) u108 108),Z1075,Z1075⟩,(R (R Z2082 u102 102) u120 120),(R u63 Z3125 63)⟩,⟨⟨(R u24 Z369 24),(R Z5356 u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1322 90),(R (R (R Z7286 u44 44) u108 108) u122 122),(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2352,Z3318⟩,⟨⟨Z618,(R (R Z6150 u44 44) u108 108),Z618,Z618⟩,⟨(R u90 Z1532 90),(R (R Z7662 u44 44) u108 108),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2535 113),Z3642⟩,⟨⟨(R u79 Z757 79),Z6660,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,(R (R Z7810 u44 44) u108 108),Z1897,Z1897⟩,(R u113 Z2738 113),Z3883⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5136,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u24 Z1092 24),(R (R Z7164 u44 44) u108 108),(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2125,Z3195⟩,⟨⟨(R u65 Z446 65),(R Z5451 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1366 u31 31),(R (R Z7357 u44 44) u108 108),(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2381,Z3433⟩,⟨⟨Z676,(R Z6346 u122 122),Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7693,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2551 49),Z3706⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6890,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1934 38),(R (R (R Z7847 u44 44) u108 108) u122 122),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2806,(R (R Z4244 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4781 u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,Z6975,Z961,Z961⟩,Z2024,Z2977⟩,⟨⟨(R u65 Z232 65),(R (R Z5244 u84 84) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),Z7227,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R (R Z2183 u108 108) u122 122),(R u127 Z3251 127)⟩,⟨⟨(R u90 Z501 90),(R Z5847 u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1424 90),Z7441,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2477 u44 44),Z3517⟩,⟨⟨Z716,Z6527,Z716,Z716⟩,⟨Z1789,(R (R Z7736 u44 44) u108 108),Z1789,Z1789⟩,(R u113 Z2635 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4921 u84 84) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z6998,Z1025,Z1025⟩,(R u38 Z2043 38),Z3082⟩,⟨⟨(R u15 Z315 15),(R (R Z5307 u84 84) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1264 90),Z7255,(R u90 Z1264 90),(R u90 Z1264 90)⟩,Z2319,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z557 79),(R Z6098 u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,Z7630,Z1496,Z1496⟩,(R u49 Z2522 49),Z3614⟩,⟨⟨(R u79 Z744 79),(R (R Z6610 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1845,(R Z7767 u122 122),Z1845,Z1845⟩,(R (R Z2698 u84 84) u120 120),Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5067 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1080 24),Z7034,(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2089,(R u127 Z3151 127)⟩,⟨⟨(R u68 Z392 68),(R Z5380 u86 86),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u90 Z1331 90),Z7332,(R u90 Z1331 90),(R u90 Z1331 90)⟩,Z2360,Z3324⟩,⟨⟨(R u15 Z622 15),(R Z6166 u122 122),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z7671,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u113 Z2539 113),Z3658⟩,⟨⟨(R u15 Z762 15),(R Z6670 u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R (R Z7823 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2753,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z5195 u84 84) u86 86),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1129,Z7177,Z1129,Z1129⟩,Z2134,Z3203⟩,⟨⟨(R u65 Z452 65),(R Z5500 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z7375,Z1381,Z1381⟩,Z2393,Z3451⟩,⟨⟨Z690,Z6451,Z690,Z690⟩,⟨(R u38 Z1723 38),(R (R Z7700 u44 44) u108 108),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u113 Z2573 113),Z3733⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6906,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u38 Z1939 38),(R Z2855 u120 120),(R Z4276 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4865 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z6982,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2029,(R u63 Z3024 63)⟩,⟨⟨Z247,(R (R Z5274 u84 84) u120 120),Z247,Z247⟩,⟨(R u32 (R u24 Z1197 24) 32),Z7231,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,(R (R Z2188 u108 108) u122 122),(R u127 Z3255 127)⟩,⟨⟨(R u15 Z517 15),(R Z5869 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z7450,Z1447,Z1447⟩,Z2495,Z3547⟩,⟨⟨Z720,Z6542,Z720,Z720⟩,⟨Z1812,Z7745,Z1812,Z1812⟩,Z2665,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4935 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z7009,Z1046,Z1046⟩,Z2050,Z3106⟩,⟨⟨(R u79 Z328 79),(R Z5314 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R (R Z7267 u44 44) u108 108),Z1273,Z1273⟩,Z2342,(R u63 Z3272 63)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z6122,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u32 Z1502 32),(R Z7642 u122 122),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u113 Z2527 113),Z3618⟩,⟨⟨(R u79 Z748 79),(R (R Z6634 u44 44) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1857 68),(R (R Z7788 u44 44) u108 108),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u49 Z2707 49),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5076 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1084,(R (R Z7113 u44 44) u108 108),Z1084,Z1084⟩,Z2107,(R u127 Z3162 127)⟩,⟨⟨Z406,(R (R Z5400 u86 86) u120 120),Z406,Z406⟩,⟨(R (R u90 Z1338 90) u122 122),Z7340,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z2364,Z3331⟩,⟨⟨(R u79 Z647 79),(R Z6230 u122 122),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z7680 u44 44) u108 108),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,(R u49 Z2543 49),Z3670⟩,⟨⟨(R u79 Z785 79),(R (R Z6680 u44 44) u108 108),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1926 38),Z7830,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u38 Z2773 38),Z4176⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R (R Z5201 u84 84) u86 86),(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1174,Z7186,Z1174,Z1174⟩,Z2142,Z3218⟩,⟨⟨(R Z482 u26 26),Z5591,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1390,(R Z7382 u122 122),Z1390,Z1390⟩,(R Z2398 u102 102),Z3458⟩,⟨⟨Z697,Z6466,Z697,Z697⟩,⟨(R Z1761 u102 102),Z7708,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2594,Z3741⟩,⟨⟨Z887,(R (R Z6912 u44 44) u108 108),Z887,Z887⟩,(R u38 Z1943 38),(R u24 Z2877 24),(R (R Z4301 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4895 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z6989,Z974,Z974⟩,(R u38 Z2033 38),(R u127 Z3051 127)⟩,⟨⟨Z275,(R Z5293 u84 84),Z275,Z275⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z7237 u122 122),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,(R Z2214 u44 44),(R u127 Z3259 127)⟩,⟨⟨(R u79 Z539 79),Z6050,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1470 u31 31),(R (R Z7481 u44 44) u108 108),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R Z2505 u108 108),Z3561⟩,⟨⟨(R u15 Z726 15),(R (R Z6552 u44 44) u108 108),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,Z7752,Z1817,Z1817⟩,Z2670,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4949 u86 86) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z7017 u44 44) u108 108),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R (R Z2077 u102 102) u120 120),(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u79 Z340 79),(R Z5326 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1316 90),Z7276,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2347,(R u127 Z3293 127)⟩,⟨⟨(R u68 Z602 68),Z6136,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u32 Z1514 32),Z7649,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u113 Z2531 113),Z3633⟩,⟨⟨(R u79 Z752 79),(R Z6650 u122 122),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),Z7801,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2727 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5099 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1088 24),(R (R Z7132 u44 44) u108 108),(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2112,Z3177⟩,⟨⟨(R u65 Z434 65),(R Z5414 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z7345,Z1343,Z1343⟩,(R u38 Z2368 38),Z3417⟩,⟨⟨(R u79 Z658 79),Z6302,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7688,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2547 49),Z3684⟩,⟨⟨(R u79 Z791 79),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1930 38),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5205 u84 84) u86 86) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z7192,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2146,(R Z3225 u122 122)⟩,⟨⟨Z486,Z5636,Z486,Z486⟩,⟨(R u32 Z1399 32),Z7395,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u63 (R u15 Z2417 15) 63),Z3488⟩,⟨⟨Z705,(R (R Z6476 u44 44) u108 108),Z705,Z705⟩,⟨Z1770,Z7714,Z1770,Z1770⟩,(R u49 Z2609 49),Z3760⟩,⟨⟨Z917,Z6921,Z917,Z917⟩,Z1977,(R u49 Z2920 49),(R Z4358 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4765 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,Z6960,Z940,Z940⟩,Z2004,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z5219 u84 84) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z7200,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,Z2167,(R u127 Z3248 127)⟩,⟨⟨(R u90 Z497 90),(R Z5783 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u32 Z1412 32),Z7434,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u127 (R u79 Z2446 79) 127),Z3496⟩,⟨⟨Z711,Z6510,Z711,Z711⟩,⟨Z1775,Z7730,Z1775,Z1775⟩,(R u113 Z2632 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z6994,Z985,Z985⟩,Z2040,(R u127 Z3063 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5300 u84 84) u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1259 u26 26),Z7250,(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2295,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z551 79),Z6078,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R (R Z7592 u44 44) u108 108),Z1490,Z1490⟩,(R u49 Z2515 49),Z3593⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6588,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1830,(R (R (R Z7762 u44 44) u108 108) u122 122),Z1830,Z1830⟩,(R (R Z2695 u84 84) u120 120),Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4989,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1077 24),(R (R Z7029 u44 44) u108 108),(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2083,(R u63 Z3127 63)⟩,⟨⟨(R u68 Z380 68),(R (R Z5360 u86 86) u120 120),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u90 Z1325 90),Z7290,(R u90 Z1325 90),(R u90 Z1325 90)⟩,(R u38 Z2357 38),Z3320⟩,⟨⟨(R u15 Z619 15),(R (R Z6152 u44 44) u108 108),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1533 90),Z7665,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2536 113),Z3652⟩,⟨⟨Z758,Z6662,Z758,Z758⟩,⟨Z1911,(R (R (R Z7811 u44 44) u108 108) u122 122),Z1911,Z1911⟩,(R u113 Z2739 113),Z3885⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5176,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,(R (R (R Z7166 u44 44) u108 108) u122 122),Z1093,Z1093⟩,Z2130,Z3196⟩,⟨⟨(R u65 Z447 65),Z5453,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z7359,Z1369,Z1369⟩,Z2386,Z3434⟩,⟨⟨Z682,(R (R Z6430 u44 44) u108 108),Z682,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7694,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2568 113),Z3716⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6901,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1935 38),(R (R (R Z7848 u44 44) u108 108) u122 122),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u127 Z2847 127),(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4784 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z6977 u44 44) u108 108),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2025,(R Z2989 u26 26)⟩,⟨⟨(R u65 Z237 65),(R Z5245 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z7228,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,(R Z2184 u108 108),(R u127 Z3252 127)⟩,⟨⟨Z507,(R Z5850 u120 120),Z507,Z507⟩,⟨Z1430,Z7442,Z1430,Z1430⟩,Z2478,Z3519⟩,⟨⟨Z717,(R Z6530 u122 122),Z717,Z717⟩,⟨Z1791,Z7738,Z1791,Z1791⟩,(R u113 Z2636 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4924 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1037,Z6999,Z1037,Z1037⟩,(R u38 Z2044 38),Z3086⟩,⟨⟨(R u15 Z317 15),(R Z5309 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1265 90),(R (R Z7260 u44 44) u108 108),(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2326,(R u63 Z3269 63)⟩,⟨⟨Z565,Z6108,Z565,Z565⟩,⟨Z1497,(R (R Z7638 u44 44) u108 108),Z1497,Z1497⟩,(R u49 Z2524 49),Z3615⟩,⟨⟨(R u79 Z745 79),(R (R Z6612 u44 44) u108 108),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1848 68),(R (R Z7771 u44 44) u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2699 u84 84) u120 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5068 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1081,(R (R Z7048 u44 44) u108 108),Z1081,Z1081⟩,Z2090,(R u127 Z3152 127)⟩,⟨⟨Z394,(R (R Z5394 u86 86) u120 120),Z394,Z394⟩,⟨(R u90 Z1335 90),Z7333,(R u90 Z1335 90),(R u90 Z1335 90)⟩,Z2361,Z3325⟩,⟨⟨(R u15 Z634 15),Z6194,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7673 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2540 113),Z3661⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z6674 u44 44) u108 108),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1922 u102 102),(R (R Z7824 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u38 Z2761 38),(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),(R (R Z5196 u84 84) u86 86),(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨(R u24 Z1130 24),Z7181,(R u24 Z1130 24),(R u24 Z1130 24)⟩,Z2135,Z3211⟩,⟨⟨Z455,(R Z5503 u120 120),Z455,Z455⟩,⟨Z1382,(R (R Z7378 u44 44) u108 108),Z1382,Z1382⟩,(R Z2395 u102 102),Z3452⟩,⟨⟨Z694,Z6454,Z694,Z694⟩,⟨Z1736,Z7703,Z1736,Z1736⟩,(R u113 Z2574 113),Z3735⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6907,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u38 Z1940 38),Z2871,(R Z4284 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z6983,Z969,Z969⟩,Z2030,(R u63 Z3025 63)⟩,⟨⟨(R u38 Z256 38),(R Z5288 u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u24 Z1198 24),(R (R Z7233 u44 44) u108 108),(R u24 Z1198 24),(R u24 Z1198 24)⟩,Z2189,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z518 15),(R Z5872 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z7452 u122 122),Z1452,Z1452⟩,(R Z2502 u108 108),Z3553⟩,⟨⟨Z721,Z6544,Z721,Z721⟩,⟨Z1813,Z7746,Z1813,Z1813⟩,Z2666,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4939 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1048,(R (R Z7011 u44 44) u108 108),Z1048,Z1048⟩,Z2063,Z3115⟩,⟨⟨(R u79 Z331 79),(R Z5315 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,Z7270,Z1274,Z1274⟩,Z2343,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z6126,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u32 Z1503 32),Z7644,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2528 113),Z3619⟩,⟨⟨(R u79 Z749 79),(R (R Z6636 u44 44) u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1860 68),(R (R Z7789 u44 44) u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u49 Z2713 49),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5084 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1085,Z7115,Z1085,Z1085⟩,Z2108,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5405 u86 86) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1339 90) u122 122),Z7341,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,(R u38 Z2365 38),Z3375⟩,⟨⟨(R u79 Z648 79),(R (R Z6274 u44 44) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R (R Z7681 u44 44) u108 108) u122 122),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u49 Z2544 49),Z3672⟩,⟨⟨(R u79 Z786 79),(R (R Z6682 u44 44) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1927 38),(R Z7831 u122 122),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2775,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u84 84),(R (R Z5202 u84 84) u86 86),(R (R u68 Z192 68) u84 84),(R (R u68 Z192 68) u84 84)⟩,⟨(R Z1176 u88 88),(R Z7187 u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2143,Z3219⟩,⟨⟨(R Z483 u26 26),(R Z5595 u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1392,(R (R Z7389 u44 44) u108 108),Z1392,Z1392⟩,(R Z2399 u102 102),Z3460⟩,⟨⟨Z702,Z6470,Z702,Z702⟩,⟨Z1762,Z7709,Z1762,Z1762⟩,(R u49 Z2596 49),Z3756⟩,⟨⟨(R Z888 u26 26),Z6914,(R Z888 u26 26),(R Z888 u26 26)⟩,(R u38 Z1944 38),(R u24 Z2878 24),(R (R Z4302 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4899,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z975 24),Z6990,(R u24 Z975 24),(R u24 Z975 24)⟩,Z2035,(R u127 Z3056 127)⟩,⟨⟨Z284,(R Z5294 u84 84),Z284,Z284⟩,⟨(R u24 Z1205 24),(R (R Z7243 u44 44) u108 108),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R Z2236 u108 108),(R u127 Z3260 127)⟩,⟨⟨(R u79 Z543 79),Z6054,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1471 u31 31),(R (R Z7573 u44 44) u108 108),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u49 Z2509 49),Z3572⟩,⟨⟨(R u15 Z727 15),Z6562,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,(R (R Z7754 u44 44) u108 108),Z1818,Z1818⟩,Z2671,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4950 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1071 u86 86),Z7019,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R Z2078 u102 102),(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u79 Z343 79),(R Z5345 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),(R (R Z7283 u44 44) u108 108),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2348,(R u127 Z3296 127)⟩,⟨⟨(R u68 Z605 68),Z6138,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1515 32),Z7650,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u113 Z2532 113),Z3637⟩,⟨⟨(R u79 Z753 79),(R (R Z6654 u44 44) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1874 38),(R (R Z7803 u44 44) u108 108),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u113 Z2731 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5115,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1089 24),(R (R Z7153 u44 44) u108 108),(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2113,Z3182⟩,⟨⟨(R u65 Z437 65),(R (R Z5415 u86 86) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z7346,Z1356,Z1356⟩,Z2375,Z3418⟩,⟨⟨(R u79 Z659 79),Z6306,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7689,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2548 49),Z3686⟩,⟨⟨(R u79 Z793 79),(R Z6706 u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1931 38),(R (R Z7843 u44 44) u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z4214 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5206 u84 84) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z7193,Z1181,Z1181⟩,Z2153,(R Z3226 u122 122)⟩,⟨⟨(R u90 Z488 90),(R Z5647 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u32 Z1400 32),Z7423,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u63 (R u15 Z2420 15) 63),Z3489⟩,⟨⟨Z706,Z6482,Z706,Z706⟩,⟨Z1771,Z7715,Z1771,Z1771⟩,(R u49 Z2610 49),Z3761⟩,⟨⟨Z922,Z6930,Z922,Z922⟩,Z1978,(R u49 Z2921 49),Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20514 ok20514)
