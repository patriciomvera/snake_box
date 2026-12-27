import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s31014 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495743499) (lf 90117) (lf 90117)) (node (lf 125905424130211) (lf 15032860724) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302214727) (lf 1117015867252473942) (lf 5302214727) (lf 5302214727)) (node (lf 16712122584) (lf 1071946878650482724) (lf 16712122584) (lf 16712122584))) (node (node (lf 352267) (lf 1116976278525132824) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 139646433280052) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577650839) (lf 7674521149379438624776) (lf 16577650839) (lf 16577650839)) (lf 3211577)) (node (node (lf 14161240211) (lf 819747494782468136) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 136353133035578) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 57731139018789) (lf 6125012663782550487052) (lf 57731139018789) (lf 57731139018789)) (lf 3375481)) (node (node (lf 972865490711134344) (lf 1116985074618515496) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 954875284410613892) (lf 1080981572004216918) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324327) (lf 5903651740395191353366) (lf 69826438324327) (lf 69826438324327)) (lf 15033524276))) (node (node (node (lf 1335431) (lf 1008898685708599320) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 139646433034292) (lf 100616656707747) (lf 100616656707747)) (node (lf 1513271052884099088) (lf 1117018066544164964) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3482023) (lf 8781541985277836836906) (lf 3482023) (lf 3482023))) (node (node (lf 647199) (lf 1053954473192144920) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1116992771199664182) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930329) (lf 738665112659066888) (lf 136904298930329) (lf 136904298930329)) (lf 3211591)) (node (node (lf 47832447000599) (lf 918834390816440360) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405152774043533336) (lf 15034056776) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 108203214782563847118798886) (lf 765688909446594572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 756688309341978648)) (node (node (lf 172045) (lf 119858981683244) (lf 172045) (lf 172045)) (node (lf 44535120453701) (lf 128656551526502) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913489) (lf 7969885235038023893014) (lf 62129856913489) (lf 62129856913489)) (lf 14228217914))) (node (node (node (lf 10000375941) (lf 1053925882802307096) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 128657088397364) (lf 7046766631) (lf 7046766631)) (node (lf 14698586323) (lf 1117024664016584816) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 936857581124190278) (lf 3227927) (lf 3227927))) (node (node (lf 1695919) (lf 9150548914451132366872) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126824) (lf 1080980471016194102) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101255839) (lf 7305793433487435923464) (lf 15101255839) (lf 15101255839)) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 1026913080728682536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 140200551833775) (lf 117654589980744) (lf 140200551833775) (lf 140200551833775)) (node (lf 66527500738633) (lf 6051225691885624573972) (lf 66527500738633) (lf 66527500738633)) (lf 1080947482513244184)) (node (node (lf 1302679) (lf 131955623329836) (lf 1302679) (lf 1302679)) (node (lf 57730333810761) (lf 15034171604) (lf 57730333810761) (lf 57730333810761)) (node (lf 811059) (lf 7674737332057157451802) (lf 811059) (lf 811059)) (lf 131955086680176))) (node (node (node (lf 40134926082057) (lf 1143997876691959832) (lf 40134926082057) (lf 40134926082057)) (node (lf 792726454291169416) (lf 131956025983028) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117112082825364) (lf 5903588682303826657288) (lf 117112082825364) (lf 117112082825364)) (lf 3326247)) (node (node (lf 14026940553) (lf 9371972893730832941080) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 1080987068085960758) (lf 12282388627) (lf 12282388627)) (node (lf 15101272273) (lf 6124985642184786214924) (lf 15101272273) (lf 15101272273)) (lf 3359083)) (node (node (lf 5972959257) (lf 1008923975550156840) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 1117021358502264904) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098538) (lf 6493992585651732906004) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 14228217900)) (node (node (lf 11208532131) (lf 100059450884148) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 128657088397414) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800631) (lf 8781541979780278698016) (lf 8523800631) (lf 8523800631)) (lf 1053959969877868630)))) (node (node (node (node (lf 155659) (lf 1144042957541720170) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 136347495383092) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027448519) (lf 9371972927815693402198) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563640382) (lf 7305766428382346068006) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1400971) (lf 123155503448088) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 1117024657037197364) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48934106505241) (lf 5903651732698609958920) (lf 48934106505241) (lf 48934106505241)) (lf 3359035)) (node (node (lf 10182836929063844724740) (lf 116559507259432) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974220062870) (lf 136353669906490) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1603338648727093284) (lf 7674539165976971395084) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473785)) (node (node (lf 120407194820755) (lf 4832264236) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630279) (lf 14631403622) (lf 1630279) (lf 1630279)) (node (lf 132507192090799) (lf 6272631657866327261206) (lf 132507192090799) (lf 132507192090799)) (lf 128652189450292))) (node (node (node (lf 1335443) (lf 8855193843688383250456) (lf 1335443) (lf 1335443)) (node (lf 819747502366670982) (lf 15034056756) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 132506252353743) (lf 1117024663613931632) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260681) (lf 7674737351848366751806) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 119860995751960) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 123158994010166) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454570648) (lf 7674593206973476683784) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3342663)) (node (node (lf 84023517546408279848181766) (lf 1008906383363850280) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629418) (lf 136353133035592) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66527500755045) (lf 7305793435686459179020) (lf 66527500755045) (lf 66527500755045)) (lf 819738704125280280)) (node (node (lf 4228128799) (lf 1144014369366392876) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852103) (lf 1117021364139524202) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138960) (lf 972859989864153110) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 117657073008712))) (node (node (node (lf 13221666949) (lf 83566776451096) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 119861129429044) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134467) (lf 1117018059967348836) (lf 14430134467) (lf 14430134467)) (node (lf 3195163) (lf 972891875701358672) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 1117012564556840984) (lf 2214731785) (lf 2214731785)) (node (lf 11879702697) (lf 963870382661222454) (lf 11879702697) (lf 11879702697)) (node (lf 17114554583) (lf 7453376393276635529224) (lf 17114554583) (lf 17114554583)) (lf 3424613)) (node (node (lf 13745439023113) (lf 1144006672785145896) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564833) (lf 125359358771272) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 7305604288900155785236) (lf 66528037642281) (lf 66528037642281)) (lf 92368036855848)) (node (node (lf 10805829785) (lf 15034171436) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527527676485877828) (lf 139652608196734) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2023603) (lf 972862188887408666) (lf 2023603) (lf 2023603)) (lf 15034122375))) (node (node (node (lf 79791760605869319544422404) (lf 7896026202248525037592) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96768366002312) (lf 15033221172) (lf 96768366002312) (lf 96768366002312)) (node (lf 12618104419557713788998) (lf 7305541231908302716936) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3522861)) (node (node (lf 7674638256168252833928) (lf 1143997876692369432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 9150611981338590085174) (lf 1499191) (lf 1499191)) (node (lf 123709555343520) (lf 7231790286609372577804) (lf 123709555343520) (lf 123709555343520)) (lf 3539307)) (node (node (lf 119307280507029) (lf 123159933419560) (lf 119307280507029) (lf 119307280507029)) (node (lf 15235375299) (lf 14631469260) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 6494019607249497178132) (lf 131407411962027) (lf 131407411962027)) (lf 128652189450284)) (node (node (lf 11476983971) (lf 963870381587218484) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 1080992567657365610) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130775) (lf 6272640672762163413028) (lf 16712130775) (lf 16712130775)) (lf 131956026204272)))) (node (node (node (node (lf 548883) (lf 756688303771942936) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 117653516124212) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 9150666042126304673878) (lf 1695947) (lf 1695947)) (node (lf 17114783935) (lf 891803992664358950) (lf 17114783935) (lf 17114783935))) (node (node (lf 79174300680324) (lf 1116976278525247512) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719403) (lf 123157516599350) (lf 3288719403) (lf 3288719403)) (node (lf 136903762043093) (lf 693629116385280008) (lf 136903762043093) (lf 136903762043093)) (lf 3522875)) (node (node (lf 954846693886673028) (lf 1026913080728518696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120623157) (lf 136354475212858) (lf 8120623157) (lf 8120623157)) (node (lf 125909249589412) (lf 6272613637970259607564) (lf 125909249589412) (lf 125909249589412)) (lf 3359103)) (node (node (lf 981871590588432522) (lf 14630158380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821732469624815622) (lf 139652608131198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773485231) (lf 7010528442413815775254) (lf 140203773485231) (lf 140203773485231)) (lf 116560447496246))) (node (node (node (lf 1089541) (lf 83567715909656) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 131955086458932) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353681) (lf 1117018066946818148) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535))) (node (node (lf 1302667) (lf 1080980469002928152) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1117004869988712502) (lf 16040452267) (lf 16040452267)) (node (lf 14698504347) (lf 7305676339897124077576) (lf 14698504347) (lf 14698504347)) (lf 3244363)) (node (node (lf 100615985504407) (lf 8855256902879259574312) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823216705591) (lf 125358553464904) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454243913) (lf 891789699013197836) (lf 62129454243913) (lf 62129454243913)) (lf 116558434230296)) (node (node (lf 10805829787) (lf 14228750380) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 1144050658485190776) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186128) (lf 7010483408616565243930) (lf 16175186128) (lf 16175186128)) (lf 9060532296))) (node (node (node (lf 319495) (lf 963853888912785432) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 1053959967663112244) (lf 3288670217) (lf 3288670217)) (node (lf 8043744303020015894674) (lf 1117021358502264934) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244321)) (node (node (lf 5436088337) (lf 1053965468308422680) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 119858982076470) (lf 16174686377) (lf 16174686377)) (node (lf 17114521807) (lf 7969930263337716285448) (lf 17114521807) (lf 17114521807)) (lf 3359079)) (node (node (lf 48930482233367) (lf 1117004869049188392) (lf 48930482233367) (lf 48930482233367)) (node (lf 1597507) (lf 139653010145352) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 6125039689778361270292) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 1026913083346157608)) (node (node (lf 123705863905425) (lf 131956428636204) (lf 123705863905425) (lf 123705863905425)) (node (lf 113813212455107) (lf 131956429455472) (lf 113813212455107) (lf 113813212455107)) (node (lf 135255098540210) (lf 7674638256163890004000) (lf 135255098540210) (lf 135255098540210)) (lf 128657088667754))) (node (node (node (lf 6198790635083801870468) (lf 819738701910687768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90067113590792198824411146) (lf 139653010145332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564384967) (lf 5903624711100845686792) (lf 14564384967) (lf 14564384967)) (lf 3260721)) (node (node (lf 10134659219) (lf 9150666008041444212760) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8855491097756464660534) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 7969660049559096819724) (lf 7181492323) (lf 7181492323)) (lf 3342703)) (node (node (lf 88520954912905) (lf 1053965469382164520) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289283) (lf 128657089200234) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857656139946) (lf 7969786154746709934100) (lf 130857656139946) (lf 130857656139946)) (lf 100064618266676)) (node (node (lf 15235113123) (lf 100062403674164) (lf 15235113123) (lf 15235113123)) (node (lf 936861435992506508) (lf 1144046260975550576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 765702103586127908) (lf 16577650871) (lf 16577650871)) (lf 15033221131)))) (node (node (node (node (lf 1204357) (lf 918826693161189400) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 6845694004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1958095) (lf 131956429504624) (lf 1958095) (lf 1958095)) (node (lf 3252619) (lf 8781442906086034505770) (lf 3252619) (lf 3252619))) (node (node (lf 253969) (lf 119860458881048) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 119858981830710) (lf 3154468903) (lf 3154468903)) (node (lf 136903762043033) (lf 720650714149552136) (lf 136903762043033) (lf 136903762043033)) (lf 3350935)) (node (node (lf 116558434312324) (lf 1116985074618105896) (lf 116558434312324) (lf 116558434312324)) (node (lf 3557105689) (lf 1144050653250650170) (lf 3557105689) (lf 3557105689)) (node (lf 61029942616103) (lf 7969714092754625363980) (lf 61029942616103) (lf 61029942616103)) (lf 3473791)) (node (node (lf 1812111373) (lf 131948911951916) (lf 1812111373) (lf 1812111373)) (node (lf 113263053914246) (lf 131956429389936) (lf 113263053914246) (lf 113263053914246)) (node (lf 9372026984762365821102) (lf 7674728322658879438870) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 123157517262902))) (node (node (node (lf 9463472261) (lf 119856968335384) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 14631469108) (lf 3288670247) (lf 3288670247)) (node (lf 1080987069898670224) (lf 139653010145382) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326223) (lf 936856481612562500) (lf 3326223) (lf 3326223))) (node (node (lf 1433735) (lf 1008923974476415000) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 123159530881078) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17114603739) (lf 792708308187611144) (lf 17114603739) (lf 17114603739)) (lf 3244369)) (node (node (lf 118209782145171) (lf 1116985074618155048) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 136353669906504) (lf 12819292319) (lf 12819292319)) (node (lf 57731273269289) (lf 5682272796012252938260) (lf 57731273269289) (lf 57731273269289)) (lf 123155503964184)) (node (node (lf 10671579287) (lf 117661971955756) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 1053959974776815702) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174940336) (lf 765696606027989018) (lf 16174940336) (lf 16174940336)) (lf 14228750475))) (node (node (node (lf 1368199) (lf 83569729241112) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 15034171444) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311307415701) (lf 9372063010803357253738) (lf 119311307415701) (lf 119311307415701)) (lf 3211559)) (node (node (lf 11879456909) (lf 1026904284770107416) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1144034164334379062) (lf 3691421747) (lf 3691421747)) (node (lf 1144037465285902494) (lf 5534689831825006821388) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3178857)) (node (node (lf 2214797333) (lf 1026937274548125736) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 128649974825032) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205353373736) (lf 7674566191972782178324) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 1116985075893731368)) (node (node (lf 1335331) (lf 136347495743532) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 1053967671358210148) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147479) (lf 882793494874718240) (lf 8121147479) (lf 8121147479)) (lf 119861129863254))) (node (node (node (lf 756688309946753158) (lf 9371765728147973521432) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 95668988559498) (lf 1144039658134208564) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134471) (lf 666607518621007880) (lf 14430134471) (lf 14430134471)) (lf 3424565)) (node (node (lf 10403111059) (lf 819747494782402600) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 9372062982216054931510) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772442819) (lf 6051207673089068548108) (lf 15772442819) (lf 15772442819)) (lf 3457393)) (node (node (lf 720660063086346376) (lf 1026913080863129640) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289221) (lf 119861130395734) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 936830093333495828) (lf 1957999) (lf 1957999)) (lf 14228217908)) (node (node (lf 55528894308389) (lf 4832313396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 119861129560150) (lf 1695823) (lf 1695823)) (node (lf 1693419988264484952) (lf 855774096133701668) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 125353654534244))))) (node (node (node (node (node (lf 155653) (lf 136348770959462) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 125351036928052) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449731147) (lf 1144037465016746070) (lf 7449731147) (lf 7449731147)) (node (lf 2040024) (lf 7010528451209908797478) (lf 2040024) (lf 2040024))) (node (node (lf 614411) (lf 112160387170328) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1080992560946430004) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076770979996205891734) (lf 7969669054559328321544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227961)) (node (node (lf 7748434236364146507923) (lf 92362869473320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 117661971955770) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1603338648727339076) (lf 6272586616372495335436) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408249)) (node (node (lf 972865490711117960) (lf 1144006672785391656) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026932878448541828) (lf 1117010369023246422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110620845065368920025317422) (lf 7305631311597431685142) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 125353654517812))) (node (node (node (lf 1204363) (lf 8412471985918548705304) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 14228750388) (lf 100617059377319) (lf 100617059377319)) (node (lf 12396716465226540187664) (lf 136354072559718) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3383707) (lf 1071950177185366058) (lf 3383707) (lf 3383707))) (node (node (lf 647215) (lf 1117004867975446552) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 116561924243510) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454570708) (lf 6272640657369000624136) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227975)) (node (node (lf 84022336846697872777953286) (lf 954863187835404328) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405189058061467672) (lf 13691043912) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 108203214755541699262988326) (lf 8781415867995595816972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 756688309610414104)) (node (node (lf 1302559) (lf 123157516566572) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 131955086458982) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913457) (lf 891795196571336726) (lf 62129856913457) (lf 62129856913457)) (lf 136348770959418))) (node (node (node (lf 11074117765) (lf 1116976278525018136) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 131955623329844) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916739) (lf 1144046261780856944) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 972886378143219782) (lf 3277079) (lf 3277079))) (node (node (lf 7600842271574581133446) (lf 9371909843336049639448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494582086001678942224) (lf 1117009268035223606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 17114603727) (lf 7674728314962298044424) (lf 17114603727) (lf 17114603727)) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 92365822427176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 140200551833759) (lf 1080981565829988424) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500738601) (lf 6125012668180596998164) (lf 66527500738601) (lf 66527500738601)) (lf 1116976279532273688)) (node (node (lf 1564831) (lf 136353669906476) (lf 1564831) (lf 1564831)) (node (lf 48933703852041) (lf 125358957035620) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 891797395594592282) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136353133191288))) (node (node (node (lf 79790579942186610048679940) (lf 819738699897421848) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96768366002340) (lf 136354072559668) (lf 96768366002340) (lf 96768366002340)) (node (lf 118761551593620) (lf 6051162634893771505672) (lf 118761551593620) (lf 118761551593620)) (lf 3195179)) (node (node (lf 11879587985) (lf 1053925882802782232) (lf 11879587985) (lf 11879587985)) (node (lf 100067571941522) (lf 1117015865104990262) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272225) (lf 6272559594774731063308) (lf 15101272225) (lf 15101272225)) (lf 3391851)) (node (node (lf 5972893705) (lf 8855401018067335692328) (lf 5972893705) (lf 5972893705)) (node (lf 14161600707) (lf 1144042956669141064) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545428901930) (lf 7010501419716539875348) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 125353654517804)) (node (node (lf 11476967587) (lf 100060390408244) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 131955623329894) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798679) (lf 936836690403262496) (lf 7986798679) (lf 7986798679)) (lf 15034171531)))) (node (node (node (node (lf 286731) (lf 1117024658312331376) (lf 286731) (lf 286731)) (node (lf 1026913085091496068) (lf 139646432919604) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1712335) (lf 1117010363385954390) (lf 1712335) (lf 1712335)) (node (lf 210015244697662) (lf 855775195645329446) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1663115) (lf 1026904284635660312) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 1144046255204073524) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526426882073) (lf 6272586614173472079880) (lf 66526426882073) (lf 66526426882073)) (lf 3391803)) (node (node (lf 117108257235091) (lf 963862685005807656) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 139652204838970) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909316706469) (lf 7969687071156861091852) (lf 125909316706469) (lf 125909316706469)) (lf 3187075)) (node (node (lf 86871821664394) (lf 13690634284) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687899719) (lf 128657491853418) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735759) (lf 6493992586751244533782) (lf 140203907735759) (lf 140203907735759)) (lf 136348502523956))) (node (node (node (lf 1597587) (lf 9150341748868272947224) (lf 1597587) (lf 1597587)) (node (lf 819750800968704134) (lf 125358016593972) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132506252353741) (lf 1144050659424714872) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293449) (lf 891817186803892286) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 123159530635288) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1026932877441138742) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454554264) (lf 747672311913824264) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3490121)) (node (node (lf 84023517546408279781031942) (lf 8412535045109425029160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 117661971955784) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731273498697) (lf 7674728317161321299980) (lf 57731273498697) (lf 57731273498697)) (lf 83571943997464)) (node (node (lf 2080595991) (lf 14227669036) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 1144042961903796330) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662138928) (lf 6051252716781923729434) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 14630871112))) (node (node (node (lf 13221798021) (lf 83567715975192) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 123159664312372) (lf 2751766537) (lf 2751766537)) (node (lf 14430134419) (lf 9150639028225121796196) (lf 14430134419) (lf 14430134419)) (node (lf 3277083) (lf 1071971067906293840) (lf 3277083) (lf 3277083))) (node (node (lf 3288473609) (lf 1144034162321113112) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849705) (lf 9150548930943806783542) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602655) (lf 7674737322161552801800) (lf 14698602655) (lf 14698602655)) (lf 3457381)) (node (node (lf 1677910037) (lf 116561924128808) (lf 1677910037) (lf 1677910037)) (node (lf 12819243169) (lf 15033221192) (lf 12819243169) (lf 12819243169)) (node (lf 62129453998121) (lf 7674539170375017906196) (lf 62129453998121) (lf 62129453998121)) (lf 92368305291304)) (node (node (lf 123705863954585) (lf 136354072559660) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 125359359688804) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1071941381092343834) (lf 1859795) (lf 1859795)) (lf 15034122379))) (node (node (node (lf 79791760605869320014209030) (lf 981884784525885464) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96768365985928) (lf 128657893703732) (lf 96768365985928) (lf 96768365985928)) (node (lf 12618104419557713788950) (lf 630578721601978376) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178801)) (node (node (lf 1204243) (lf 8855491081263790243864) (lf 1204243) (lf 1204243)) (node (lf 4228309031) (lf 1053942375477198902) (lf 4228309031) (lf 4228309031)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (lf 3162479)) (node (node (lf 88520954929289) (lf 1117012565630582824) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 15034122444) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 7305676346494193844244) (lf 131407411765419) (lf 131407411765419)) (lf 131950724382764)) (node (node (lf 12013854883) (lf 119858981683252) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 1117021364676395114) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 6494001601647080685604) (lf 16712130743) (lf 16712130743)) (lf 136354072715384)))) (node (node (node (node (lf 548899) (lf 6715371531134182948888) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 14630322228) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 9372062999808240975958) (lf 16040714443) (lf 16040714443)) (node (lf 17114718399) (lf 1071947978162110502) (lf 17114718399) (lf 17114718399))) (node (node (lf 918813498284261508) (lf 1143997876692123672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719399) (lf 1116992771199549494) (lf 3288719399) (lf 3288719399)) (node (lf 119311441764505) (lf 7305631303900850290696) (lf 119311441764505) (lf 119311441764505)) (lf 3162431)) (node (node (lf 116558434312338) (lf 92365822263336) (lf 116558434312338) (lf 116558434312338)) (node (lf 3691323417) (lf 139653010145338) (lf 3691323417) (lf 3691323417)) (node (lf 125909249589412) (lf 7010483400919983849484) (lf 125909249589412) (lf 125909249589412)) (lf 3383707)) (node (node (lf 2214813717) (lf 15032811564) (lf 2214813717) (lf 2214813717)) (node (lf 98531217821735768226848774) (lf 125359359623268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144046262788374734) (lf 855766399552307222) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 963870384875814966))) (node (node (node (lf 2483101701) (lf 112160386940952) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 136353133035572) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898670284) (lf 1144039664711090276) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3244303) (lf 7969885260326791331908) (lf 3244303) (lf 3244303))) (node (node (lf 1433739) (lf 1117009266021957656) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 1144026467752984630) (lf 12819226791) (lf 12819226791)) (node (lf 120410617757850) (lf 7453250292487068925960) (lf 120410617757850) (lf 120410617757850)) (lf 3342667)) (node (node (lf 118208171548823) (lf 9150404808059149271080) (lf 118208171548823) (lf 118208171548823)) (node (lf 11732412989545260630046) (lf 14227914824) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 62129454243881) (lf 8781541968785162420236) (lf 62129454243881) (lf 62129454243881)) (lf 963853892201398296)) (node (node (lf 10805829783) (lf 14631403564) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 119861130461270) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175186096) (lf 7305631313796454940698) (lf 16175186096) (lf 16175186096)) (lf 6845693963))) (node (node (node (lf 581639) (lf 119856968400920) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 1080981565829988404) (lf 7046832169) (lf 7046832169)) (node (lf 119311307530437) (lf 1117024657037197414) (lf 119311307530437) (lf 119311307530437)) (lf 3277089)) (node (node (lf 5436219409) (lf 1080987066072694808) (lf 5436219409) (lf 5436219409)) (node (lf 132503030800529) (lf 1053962171786805302) (lf 132503030800529) (lf 132503030800529)) (node (lf 17114521759) (lf 936823496263729160) (lf 17114521759) (lf 17114521759)) (lf 3408231)) (node (node (lf 1677910025) (lf 963886879764824104) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 125351171489864) (lf 4765294659) (lf 4765294659)) (node (lf 108807456308923179341512744) (lf 6272613642368306118676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1080956277062172679)) (node (node (lf 15100813465) (lf 136354475212844) (lf 15100813465) (lf 15100813465)) (node (lf 120410416455883) (lf 136354475966584) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 8781442900588476366880) (lf 2023543) (lf 2023543)) (lf 131955623551088))) (node (node (node (lf 684626317392527492) (lf 8633895965198249279512) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 125351171489844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577667287) (lf 7231790284410349322248) (lf 16577667287) (lf 16577667287)) (lf 3309873)) (node (node (lf 10403094675) (lf 9372026936926361485336) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 9371999931821271629878) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772459235) (lf 666609717644263436) (lf 15772459235) (lf 15772459235)) (lf 3375473)) (node (node (lf 119307817394325) (lf 1080987067146436648) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840311491) (lf 131955624083568) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857655943338) (lf 7674737328758622568468) (lf 130857655943338) (lf 130857655943338)) (lf 9328607284)) (node (node (lf 1351717) (lf 1080963973643681844) (lf 1351717) (lf 1351717)) (node (lf 114362968260748) (lf 1144050659022061688) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144050661371592886) (lf 8781415881189735350308) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 136354475335800)))) (node (node (node (node (lf 1335429) (lf 954855490180153368) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 128649974579252) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712209) (lf 136354476015736) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 8781505956480817807402) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 123158993764376) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 123157516714038) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 6125057697579801018376) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 1237015) (lf 1144006672784982056) (lf 1237015) (lf 1237015)) (node (lf 8120606761) (lf 14228750408) (lf 8120606761) (lf 8120606761)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (lf 3539327)) (node (node (lf 221205) (lf 136347495333932) (lf 221205) (lf 221205)) (node (lf 117661100425350) (lf 136354475901048) (lf 117661100425350) (lf 117661100425350)) (node (lf 1144046262788145326) (lf 7969876227838769135638) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 1053942377691824182))) (node (node (node (lf 10000343173) (lf 123155503218712) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 15034122292) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898653840) (lf 1080992568462671978) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195157) (lf 972885278631592004) (lf 3195157) (lf 3195157))) (node (node (lf 1695879) (lf 8412679151501408124952) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1026937275487649846) (lf 1450033) (lf 1450033)) (node (lf 15101288607) (lf 7305766411889671651336) (lf 15101288607) (lf 15101288607)) (lf 3293521)) (node (node (lf 118209782210711) (lf 112161460912168) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 139652204838984) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642341) (lf 5903633724897170210836) (lf 66528037642341) (lf 66528037642341)) (lf 1026904287253135384)) (node (node (lf 12819095707) (lf 14631469100) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 1080981572541087830) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 7305793443383040573466) (lf 974947) (lf 974947)) (lf 14631403659))) (node (node (node (lf 1630343) (lf 1053925882802372632) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 125358956118068) (lf 92919941079177) (lf 92919941079177)) (node (lf 118761551708356) (lf 9372063014101892137072) (lf 118761551708356) (lf 118761551708356)) (lf 3227943)) (node (node (lf 14026940557) (lf 8634103130781108699160) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1026943872557416502) (lf 3959857203) (lf 3959857203)) (node (lf 1144037465285836958) (lf 5682263784414951669772) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3228009)) (node (node (lf 1677893641) (lf 116559507669032) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 131948912361544) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227)) (lf 9328558124)) (node (node (lf 2617548835) (lf 1117021358502264876) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 1080989269122482276) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147447) (lf 7674737335355692335136) (lf 8121147447) (lf 8121147447)) (lf 123159664713814))) (node (node (node (lf 1138699) (lf 112160387055640) (lf 1138699) (lf 1138699)) (node (lf 1053937981793255562) (lf 128649974825012) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134423) (lf 5903633718300100444168) (lf 14430134423) (lf 14430134423)) (lf 3473717)) (node (node (lf 12013723795) (lf 116559507193896) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 14227669050) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772442787) (lf 6272568601973985820684) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 8855464068462118993960) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907840311429) (lf 123159665279062) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929895) (lf 972858890352525332) (lf 62129856929895) (lf 62129856929895)) (lf 117656804573236)) (node (node (lf 55528894341157) (lf 13690683444) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 1026943874704900182) (lf 5436465227) (lf 5436465227)) (node (lf 16712122584) (lf 891802893152731172) (lf 16712122584) (lf 16712122584)) (lf 1117018061242564708))))) (node (node (node (node (node (lf 286725) (lf 139646433280011) (lf 286725) (lf 286725)) (node (lf 92370051022980) (lf 6845579316) (lf 92370051022980) (lf 92370051022980)) (node (lf 7449731143) (lf 8634103164865969160278) (lf 7449731143) (lf 7449731143)) (node (lf 2089087) (lf 8781415882289246978086) (lf 2089087) (lf 2089087))) (node (node (lf 1155211) (lf 116558433681432) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1117021358502264884) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 675614717875765256) (lf 1777753) (lf 1777753)) (lf 3277113)) (node (node (lf 1220629) (lf 92363808997416) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 15034122298) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1603338648727339044) (lf 7010456379322219577356) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424633)) (node (node (lf 1269787) (lf 9150638995239772962856) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 15034171596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735787) (lf 7969714098252183502870) (lf 140203907735787) (lf 140203907735787)) (lf 6845530123))) (node (node (node (lf 1335435) (lf 756688307127386136) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 117661435084852) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123709085573325) (lf 139652607492198) (lf 123709085573325) (lf 123709085573325)) (node (lf 3178761) (lf 891809490222497840) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 1144026465739718680) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 963882482657837110) (lf 11879702699) (lf 11879702699)) (node (lf 1008925627905638552) (lf 6494001586253917896712) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260743)) (node (node (lf 84023517438318590189256710) (lf 7896026211044618059816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189057927249944) (lf 128656551526472) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 108203214782563847118569510) (lf 7969786150348663422988) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 83571943833624)) (node (node (lf 2214846491) (lf 1053942375476805676) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 136353133035622) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856716849) (lf 7969930271034297679894) (lf 62129856716849) (lf 62129856716849)) (lf 14228185160))) (node (node (node (lf 13221601413) (lf 1143997876691894296) (lf 13221601413) (lf 13221601413)) (node (lf 3288670245) (lf 136353669906484) (lf 3288670245) (lf 3288670245)) (node (lf 14295916691) (lf 1144050659827368056) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 1071965570348154950) (lf 3293463) (lf 3293463))) (node (node (lf 1187857) (lf 123159933288472) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 1144030865799495734) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 17114603679) (lf 7969876220142187741192) (lf 17114603679) (lf 17114603679)) (lf 3375461)) (node (node (lf 7896026205551422750854) (lf 1080956277062434856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1144019320927797406) (lf 15034171464) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 57731139051561) (lf 6272586620770541846548) (lf 57731139051561) (lf 57731139051561)) (lf 1116976279800709144)) (node (node (lf 1318945) (lf 139652204838956) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 131956026802288) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023651) (lf 8781541976481743814682) (lf 2023651) (lf 2023651)) (lf 117661972357206))) (node (node (node (lf 79791760533807327459983364) (lf 918834389742698520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792726454291169416) (lf 139652607492148) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1761367) (lf 6272523563778688778248) (lf 1761367) (lf 1761367)) (lf 3391789)) (node (node (lf 14027071633) (lf 1080947480969658392) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 1144037462869262390) (lf 3557072917) (lf 3557072917)) (node (lf 15101206689) (lf 6493920523659648335884) (lf 15101206689) (lf 15101206689)) (lf 3441003)) (node (node (lf 88520954929301) (lf 9150548923247225389096) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 1117024657037197384) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 7305649324896429572116) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 6845464587)) (node (node (lf 12013838499) (lf 112162400288820) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 136353669906534) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798647) (lf 8781587015776552484896) (lf 7986798647) (lf 7986798647)) (lf 14630567947)))) (node (node (node (node (lf 548875) (lf 1144050654123114616) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 13690798132) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 1144031961552830550) (lf 16040730831) (lf 16040730831)) (node (lf 17114783983) (lf 8781505954281794551846) (lf 17114783983) (lf 17114783983))) (node (node (lf 1155085) (lf 83569729404952) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 1144050653250650164) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426767385) (lf 7305604282303086018568) (lf 66526426767385) (lf 66526426767385)) (lf 3440955)) (node (node (lf 117108257235077) (lf 119858042142760) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421737) (lf 1117010363385823290) (lf 3691421737) (lf 3691421737)) (node (lf 15369781444) (lf 6051252709085342334988) (lf 15369781444) (lf 15369781444)) (lf 3219847)) (node (node (lf 981871590588432522) (lf 14227505196) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98530627489893313900199942) (lf 131956026736752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735727) (lf 747680008495218710) (lf 140203907735727) (lf 140203907735727)) (lf 136348770959412))) (node (node (node (lf 1597603) (lf 9371702677753190219800) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 13691043892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085556881) (lf 125359358787684) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326217) (lf 936853183077679166) (lf 3326217) (lf 3326217))) (node (node (lf 1433745) (lf 1026937273474383896) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 112162400682038) (lf 11745452199) (lf 11745452199)) (node (lf 14698569931) (lf 6494019600652427411464) (lf 14698569931) (lf 14698569931)) (lf 3162443)) (node (node (lf 100615582834835) (lf 819747498003709992) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414162721943142426) (lf 14631469128) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273498665) (lf 882782499758440460) (lf 57731273498665) (lf 57731273498665)) (lf 83572212432920)) (node (node (lf 4228112411) (lf 117653516124204) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1117024662674407536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792259289136) (lf 6125039693076896153626) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 15033524296))) (node (node (node (lf 73735) (lf 112160387006488) (lf 73735) (lf 73735)) (node (lf 7046766629) (lf 1026938369496236084) (lf 7046766629) (lf 7046766629)) (node (lf 14698569923) (lf 9150666049822886068324) (lf 14698569923) (lf 14698569923)) (lf 3293467)) (node (node (lf 5435957257) (lf 1026943870544150552) (lf 5435957257) (lf 5435957257)) (node (lf 16174686383) (lf 123159933534262) (lf 16174686383) (lf 16174686383)) (node (lf 17114554575) (lf 7969885227341442498568) (lf 17114554575) (lf 17114554575)) (lf 3506533)) (node (node (lf 18143619768329) (lf 123158993895464) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450145) (lf 131956428636232) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 7969687075554907602964) (lf 66527500509225) (lf 66527500509225)) (lf 819747500218302504)) (node (node (lf 15100813471) (lf 125359358771244) (lf 15100813471) (lf 15100813471)) (node (lf 1486230763019452426) (lf 15034122342) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859763) (lf 738678306798600224) (lf 1859763) (lf 1859763)) (lf 14227914763))) (node (node (node (lf 92919001325701) (lf 1008906382290108440) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 131956428636212) (lf 1400875) (lf 1400875)) (node (lf 14564384979) (lf 5534689829625983565832) (lf 14564384979) (lf 14564384979)) (lf 3211569)) (node (node (lf 1543675923) (lf 9150638986443679940632) (lf 1543675923) (lf 1543675923)) (node (lf 4228309015) (lf 1116992771199909942) (lf 4228309015) (lf 4228309015)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 119307817394327) (lf 1026943871617892392) (lf 119307817394327) (lf 119307817394327)) (node (lf 11953940559313576148996) (lf 125358554316900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129207851638955) (lf 7969759133148945661972) (lf 129207851638955) (lf 129207851638955)) (lf 136348770959404)) (node (node (lf 15235080355) (lf 123157516566580) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 1144042962440667242) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783959) (lf 747687705076613156) (lf 17114783959) (lf 17114783959)) (lf 139652607598718)))) (node (node (node (node (lf 1106053) (lf 756688304174596120) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 15032975412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695943) (lf 125359359737956) (lf 1695943) (lf 1695943)) (node (lf 140204243271870) (lf 7969786166841337839658) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 112159850864778) (lf 116561923997720) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228259887) (lf 112162400436278) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930391) (lf 7674566185375712411656) (lf 136904298930391) (lf 136904298930391)) (lf 3244351)) (node (node (lf 954846693886673028) (lf 1053934678895394856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120623145) (lf 136347495743546) (lf 8120623145) (lf 8120623145)) (node (lf 15369535652) (lf 7305631306099873546252) (lf 15369535652) (lf 15369535652)) (lf 3408255)) (node (node (lf 2214813709) (lf 125351036878892) (lf 2214813709) (lf 2214813709)) (node (lf 98531217821735768159698950) (lf 15034056806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144046262788374702) (lf 8781505945485701529622) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 119858982379574))) (node (node (node (lf 4630585349) (lf 116558433452056) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 139651667968052) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229322190992) (lf 131956428636262) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260687) (lf 891820485338775620) (lf 3260687) (lf 3260687))) (node (node (lf 1695883) (lf 1144030863786229784) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 963886880704348214) (lf 16040452263) (lf 16040452263)) (node (lf 15101288663) (lf 765686710423339016) (lf 15101288663) (lf 15101288663)) (lf 3178833)) (node (node (lf 118209782161559) (lf 9371765736944066543656) (lf 118209782161559) (lf 118209782161559)) (node (lf 11732696719070564040734) (lf 128657088397384) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 66527500755017) (lf 936825695286984716) (lf 66527500755017) (lf 66527500755017)) (lf 963853892469833752)) (node (node (lf 12819112095) (lf 15034056748) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 123159665344598) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124760752) (lf 7674566195271317061658) (lf 132507124760752) (lf 132507124760752)) (lf 128652189450312))) (node (node (node (lf 1122439) (lf 123155503284248) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 1117010363385823284) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307530389) (lf 1144050653250650214) (lf 119311307530389) (lf 119311307530389)) (lf 3195173)) (node (node (lf 9731940489) (lf 1117015863091724312) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 1080983769551077430) (lf 16174686353) (lf 16174686353)) (node (lf 1144037465285902542) (lf 972852293282758664) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3424615)) (node (node (lf 48929945346057) (lf 119860995883048) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 1080989262411497544) (lf 5033730115) (lf 5033730115)) (node (lf 108807751456828358694338600) (lf 7010483405318030360596) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 1080956277062172683)) (node (node (lf 15100813457) (lf 139653010145324) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 139653010849918) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523817079) (lf 7305793446681575456800) (lf 8523817079) (lf 8523817079)) (lf 136353670062200))) (node (node (node (lf 756683911430455428) (lf 8855256894083166552088) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 1080989262411497524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564384919) (lf 7305577260705321746440) (lf 14564384919) (lf 14564384919)) (lf 3326257)) (node (node (lf 12013707411) (lf 9372062965723380514840) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 9150666024534118629430) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (lf 3408241)) (node (node (lf 119307280490633) (lf 1117015864165466152) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182403) (lf 136353670594680) (lf 125908377182403) (lf 125908377182403)) (node (lf 129207784521898) (lf 7969885233938512265236) (lf 129207784521898) (lf 129207784521898)) (lf 9328721972)) (node (node (lf 29140078370853) (lf 1116992771199516724) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713499443340) (lf 123159933796438) (lf 112713499443340) (lf 112713499443340)) (node (lf 2039929) (lf 7969786163542802956324) (lf 2039929) (lf 2039929)) (lf 136354475368568)))) (node (node (node (node (lf 1597573) (lf 7895963151853741735960) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 131948912115764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513254010252492816) (lf 139653010899070) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3350935) (lf 8781532978078582079530) (lf 3350935) (lf 3350935))) (node (node (lf 647185) (lf 1026932875427872792) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 1026920777310076982) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493337) (lf 6272631650169745866760) (lf 123709622493337) (lf 123709622493337)) (lf 3195205)) (node (node (lf 30238650343447) (lf 819747495050919976) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120606745) (lf 117661435084872) (lf 8120606745) (lf 8120606745)) (node (lf 61029808136231) (lf 738667311682322444) (lf 61029808136231) (lf 61029808136231)) (lf 9060286475)) (node (node (lf 2214764557) (lf 139646432870444) (lf 2214764557) (lf 2214764557)) (node (lf 117661570228358) (lf 139653010784382) (lf 117661570228358) (lf 117661570228358)) (node (lf 1144045712696787118) (lf 882787997316579350) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 1116992772206690358))) (node (node (node (lf 11074084997) (lf 1026904284635430936) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 125358553464884) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 1117021365481701482) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 1071964470836527172) (lf 3162391) (lf 3162391))) (node (node (lf 1433759) (lf 8634040080386325397528) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 116560447193142) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101255887) (lf 7674701293364533772296) (lf 15101255887) (lf 15101255887)) (lf 3342673)) (node (node (lf 6715326495144419672198) (lf 116559507423272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325167) (lf 123159664312392) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227529) (lf 7305586274501646270484) (lf 62129454227529) (lf 62129454227529)) (lf 83571944243224)) (node (node (lf 1302683) (lf 15034122284) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 1117010369560117334) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 7674728324857902694426) (lf 974899) (lf 974899)) (lf 15034056843))) (node (node (node (lf 1122313) (lf 1080947480969248792) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 14630567988) (lf 97318121824393) (lf 97318121824393)) (node (lf 118761551708308) (lf 5460866824533992112136) (lf 118761551708308) (lf 118761551708308)) (lf 3260711)) (node (node (lf 10805715081) (lf 8855464059666025971736) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 123157516959798) (lf 3959873587) (lf 3959873587)) (node (lf 1144037465017401502) (lf 5903624713299868942348) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3309929)) (node (node (lf 2214797321) (lf 1117009267095699496) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 136347495743560) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 720657311219318804) (lf 61030076604459) (lf 61030076604459)) (lf 100064886702124)) (node (node (lf 2885984291) (lf 1117024657037197356) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 1117018066141511780) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800679) (lf 7969885240535582031904) (lf 8523800679) (lf 8523800679)) (lf 1026938372113596502))) (node (node (node (lf 106507) (lf 116558433566744) (lf 106507) (lf 106507)) (node (lf 128654538793098) (lf 131948912361524) (lf 128654538793098) (lf 128654538793098)) (node (lf 16577650887) (lf 6124994647185017716744) (lf 16577650887) (lf 16577650887)) (lf 3522869)) (node (node (lf 14161207443) (lf 123156576960552) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 136347495497786) (lf 135802505322647) (lf 135802505322647)) (node (lf 1053967672365564066) (lf 6493929530858903093260) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3359091)) (node (node (lf 972865490711134356) (lf 9150611973642008690728) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377182341) (lf 117661435215958) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574827) (lf 8781623037976501747732) (lf 69826572574827) (lf 69826572574827)) (lf 14630871092)) (node (node (lf 88255274378863047984037892) (lf 14227554356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 123159664443478) (lf 5436465223) (lf 5436465223)) (node (lf 2040054) (lf 936838889426518052) (lf 2040054) (lf 2040054)) (lf 128649974824971))))) (node (node (node (node (node (lf 548869) (lf 1117021359777448042) (lf 548869) (lf 548869)) (node (lf 125355601207458) (lf 131948912001076) (lf 125355601207458) (lf 125355601207458)) (node (lf 14027448523) (lf 9150611998930776129622) (lf 14027448523) (lf 14027448523)) (node (lf 210015244697710) (lf 792724800862027814) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1269899) (lf 119856968564760) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 1144042956669141044) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882121) (lf 8781325793804024987656) (lf 66526426882121) (lf 66526426882121)) (lf 3309881)) (node (node (lf 3556974613) (lf 112161460748328) (lf 3556974613) (lf 3556974613)) (node (lf 1107986125593821334) (lf 128657088397370) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1603336999258325028) (lf 7305604284502109274124) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 10404224882845061103626) (lf 9150666016837537234984) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026937276964839556) (lf 125358956970084) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507192090831) (lf 720658410730946582) (lf 132507192090831) (lf 132507192090831)) (lf 128651921014836))) (node (node (node (lf 1597579) (lf 8633832914803465977880) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 14631403572) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 132505178595533) (lf 1117021365079048298) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227913) (lf 1071953475720249392) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 963886878691082264) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 119860459126838) (lf 11879702695) (lf 11879702695)) (node (lf 1117012018962530456) (lf 7305658325498614562824) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3293511)) (node (node (lf 84023517546404981246148614) (lf 981884785599627304) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 131955086458952) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129454243941) (lf 792710507210866700) (lf 62129454243941) (lf 62129454243941)) (lf 83572212269080)) (node (node (lf 2214846487) (lf 1080963973643681836) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 1080992567120494698) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454063665) (lf 936831192845123606) (lf 62129454063665) (lf 62129454063665)) (lf 14228217928))) (node (node (node (lf 11074183301) (lf 819738698689445912) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 139652204838964) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 1080989262411513956) (lf 14698602707) (lf 14698602707)) (node (lf 3326231) (lf 1071967769371410506) (lf 3326231) (lf 3326231))) (node (node (lf 3288473613) (lf 1026940572009267224) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 1008923976489680950) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602703) (lf 882780300735184904) (lf 14698602703) (lf 14698602703)) (lf 3391845)) (node (node (lf 1253401) (lf 1116985074618269736) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 136354072559688) (lf 1564849) (lf 1564849)) (node (lf 66528037642313) (lf 7010456383720266088468) (lf 66528037642313) (lf 66528037642313)) (lf 1143997877296545816)) (node (node (lf 1297054836638023696) (lf 1117010363385823276) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 57730333745161) (lf 136354073313400) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023635) (lf 936833391868379162) (lf 2023635) (lf 2023635)) (lf 14631469195))) (node (node (node (lf 79791760605864921497911300) (lf 954863186761662488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919873962120) (lf 125359358771252) (lf 92919873962120) (lf 92919873962120)) (node (lf 48934106488855) (lf 6493884492663606050824) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 14027202705) (lf 1116976278525493272) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 1026920777444524086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622460577) (lf 7010429357724455305228) (lf 123709622460577) (lf 123709622460577)) (lf 3457387)) (node (node (lf 84122774184073) (lf 9371909852132142661672) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 1144050653250650184) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 738671709728833556) (lf 131407411962059) (lf 131407411962059)) (lf 9328967724)) (node (node (lf 15235063971) (lf 116560446799924) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 139652204839014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114800375) (lf 972865487422292000) (lf 17114800375) (lf 17114800375)) (lf 128657491320938)))) (node (node (node (node (lf 286739) (lf 756688303235072024) (lf 286739) (lf 286739)) (node (lf 125355601207428) (lf 14227669044) (lf 125355601207428) (lf 125355601207428)) (node (lf 13893198023) (lf 9150639020528540401750) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388927) (lf 7674737338654227218470) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112709673787525) (lf 1080947480969412632) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 112162400321590) (lf 1433647) (lf 1433647)) (node (lf 123709622509781) (lf 7674539163777948139528) (lf 123709622509781) (lf 123709622509781)) (lf 3473723)) (node (node (lf 83572884127876) (lf 123156577026088) (lf 83572884127876) (lf 83572884127876)) (node (lf 3691421721) (lf 136354072559674) (lf 3691421721) (lf 3691421721)) (node (lf 15369781412) (lf 6125039685380314759180) (lf 15369781412) (lf 15369781412)) (lf 3416479)) (node (node (lf 119857371897994) (lf 117653515960364) (lf 119857371897994) (lf 119857371897994)) (node (lf 98531217785703672605851654) (lf 136354073247864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485263) (lf 6494019608349008805910) (lf 140203773485263) (lf 140203773485263)) (lf 100064886734902))) (node (node (node (lf 7158066364012550996100) (lf 83566373732376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 128656551526452) (lf 1384489) (lf 1384489)) (node (lf 132505178579089) (lf 1080989269927788644) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162383) (lf 1071961172301643838) (lf 3162383) (lf 3162383))) (node (node (lf 1695889) (lf 116558433927192) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1080976072969682998) (lf 12819226795) (lf 12819226795)) (node (lf 14698569883) (lf 7010528434717234380808) (lf 14698569883) (lf 14698569883)) (lf 3195211)) (node (node (lf 118207768879251) (lf 8633895973994342301736) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 15034122312) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 7674737324360576057356) (lf 66528037642343) (lf 66528037642343)) (lf 116558434197528)) (node (node (lf 4228112407) (lf 6845693996) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 1144046260438679664) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507191877809) (lf 6272613645666841002010) (lf 132507191877809) (lf 132507191877809)) (lf 125353654517832))) (node (node (node (lf 188423) (lf 116558433517592) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 117654589980724) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 9372063007504822370404) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 3288604689) (lf 123155503693848) (lf 3288604689) (lf 3288604689)) (node (lf 11879653521) (lf 1026940574022533174) (lf 11879653521) (lf 11879653521)) (node (lf 17114554527) (lf 891787499989942280) (lf 17114554527) (lf 17114554527)) (lf 3539301)) (node (node (lf 2214797335) (lf 112161461157928) (lf 2214797335) (lf 2214797335)) (node (lf 12752126112) (lf 136354475212872) (lf 12752126112) (lf 12752126112)) (node (lf 108807751488355205487820872) (lf 6051252713483388846100) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 123156577738792)) (node (node (lf 10805780625) (lf 128657893703724) (lf 10805780625) (lf 10805780625)) (node (lf 12175328513094792527882) (lf 128657894572138) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1728691) (lf 8781415878990712094752) (lf 1728691) (lf 1728691)) (lf 14228217958))) (node (node (node (lf 92919001391241) (lf 8412535036313332006936) (lf 92919001391241) (lf 92919001391241)) (node (lf 58827831877675) (lf 136354475212852) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311441748119) (lf 5682263782215928414216) (lf 119311441748119) (lf 119311441748119)) (lf 3244337)) (node (node (lf 1812127763) (lf 9371999915328597213208) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 1144014369366786102) (lf 3691307031) (lf 3691307031)) (node (lf 7181475939) (lf 7674512144379207122956) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 119307280507017) (lf 123156577435688) (lf 119307280507017) (lf 119307280507017)) (node (lf 11953940559313576148996) (lf 14228750438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130857656139978) (lf 7305703368091958116372) (lf 130857656139978) (lf 130857656139978)) (lf 139647305891884)) (node (node (lf 12013887651) (lf 1026920777309929524) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260804) (lf 1117024663211278448) (lf 114362968260804) (lf 114362968260804)) (node (lf 17114783927) (lf 7969759141945038684196) (lf 17114783927) (lf 17114783927)) (lf 125359359090788)))) (node (node (node (node (lf 1138821) (lf 756688305114120216) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 125351037042740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 15034171494) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 792726999885283370) (lf 3187075) (lf 3187075))) (node (node (lf 112159649513604) (lf 963882480644571160) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449485359) (lf 116560446947382) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509721) (lf 7969714090555602108424) (lf 123709622509721) (lf 123709622509721)) (lf 3309887)) (node (node (lf 116558232961156) (lf 1080956277062271016) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120623129) (lf 1117024657037197370) (lf 8120623129) (lf 8120623129)) (node (lf 61029942616135) (lf 7674566187574735667212) (lf 61029942616135) (lf 61029942616135)) (lf 3441023)) (node (node (lf 270363) (lf 6845530156) (lf 270363) (lf 270363)) (node (lf 963883583311200390) (lf 128657894506602) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080995317913600174) (lf 7305793441184017317910) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 123157517230134))) (node (node (node (lf 4630814725) (lf 963853888912719896) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 117661971955764) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080978823360118928) (lf 136354475212902) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3293455) (lf 7969930296323065118788) (lf 3293455) (lf 3293455))) (node (node (lf 1302663) (lf 981902376712192024) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 119860995997750) (lf 16040583343) (lf 16040583343)) (node (lf 15101288655) (lf 8781415865796572561416) (lf 15101288655) (lf 15101288655)) (lf 3211601)) (node (node (lf 100615985488019) (lf 123156577075240) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 131955623329864) (lf 12819292335) (lf 12819292335)) (node (lf 66527500754985) (lf 972854492306014220) (lf 66527500754985) (lf 66527500754985)) (lf 119856969113624)) (node (node (lf 1319071) (lf 136353133035564) (lf 1319071) (lf 1319071)) (node (lf 57729796874309) (lf 1026938377012543574) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507124760752) (lf 7969714100451206758426) (lf 132507124760752) (lf 132507124760752)) (lf 136348770959432))) (node (node (node (lf 1237127) (lf 1026904284635496472) (lf 1237127) (lf 1237127)) (node (lf 7046766601) (lf 1144031961552699444) (lf 7046766601) (lf 7046766601)) (node (lf 117112149942421) (lf 9150666053121420951658) (lf 117112149942421) (lf 117112149942421)) (lf 3162407)) (node (node (lf 10805715085) (lf 1144037460855996440) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026295952) (lf 1117012566570106934) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1008926177661403294) (lf 1071931485487693832) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3457383)) (node (node (lf 5972893719) (lf 123159530766376) (lf 5972893719) (lf 5972893719)) (node (lf 5033746499) (lf 1117018059967332424) (lf 5033746499) (lf 5033746499)) (node (lf 108807751488355205487591464) (lf 7305631310497920057364) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 1116985075625295912)) (node (node (lf 1008894837821472912) (lf 1117018059967332396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410282221763) (lf 125358553481316) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 7674728328156437577760) (lf 8121147495) (lf 8121147495)) (lf 139652204945534))) (node (node (node (lf 756688309476966532) (lf 9150404799263056248856) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129204361715875) (lf 1117018059967332404) (lf 129204361715875) (lf 129204361715875)) (node (lf 119311441649815) (lf 7674512142180183867400) (lf 119311441649815) (lf 119311441649815)) (lf 3391797)) (node (node (lf 14161191059) (lf 92362466754600) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9372026953419035902006) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789603) (lf 5682272791614206427148) (lf 15369789603) (lf 15369789603)) (lf 3441009)) (node (node (lf 119307817394313) (lf 1144037461929738280) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 139652205478014) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071985919098699946) (lf 891794097059708948) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 14228185140)) (node (node (lf 55528357437477) (lf 1144014369366392884) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968211596) (lf 1026940576170016854) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121032793) (lf 792723701350400036) (lf 8121032793) (lf 8121032793)) (lf 125351171489803)))) (node (node (node (node (lf 1204359) (lf 981877087944376344) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 136347495497780) (lf 96218610196643) (lf 96218610196643)) (node (lf 12396716465226540187664) (lf 1080989269525135460) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3449251) (lf 891806191687614506) (lf 3449251) (lf 3449251))) (node (node (lf 385055) (lf 112160387416088) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 100062403821622) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026649) (lf 6493992579054663139336) (lf 136903762026649) (lf 136903762026649)) (lf 3162439)) (node (node (lf 47830836387863) (lf 819747495990444072) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120508441) (lf 14631403592) (lf 8120508441) (lf 8120508441)) (node (lf 108203214782563847118798918) (lf 7969759128750899150860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 136348770959367)) (node (node (lf 270349) (lf 116560446799916) (lf 270349) (lf 270349)) (node (lf 963883583311200390) (lf 1117018065604640868) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 7674737329858134196246) (lf 1974385) (lf 1974385)) (lf 1116992772475125814))) (node (node (node (lf 13221568645) (lf 83569729175576) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 14227914804) (lf 2751782921) (lf 2751782921)) (node (lf 14430150867) (lf 1144042963245973610) (lf 14430150867) (lf 14430150867)) (node (lf 3211543) (lf 7969930297422576746566) (lf 3211543) (lf 3211543))) (node (node (lf 1695903) (lf 8855401009271242670104) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 1053958873251921974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 17114603735) (lf 855758702970912776) (lf 17114603735) (lf 17114603735)) (lf 3359063)) (node (node (lf 7895918115861830975622) (lf 123156577189928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325151) (lf 1026938369496236104) (lf 17114325151) (lf 17114325151)) (node (lf 62129454227497) (lf 7674521155976508391444) (lf 62129454227497) (lf 62129454227497)) (lf 83569729011723)) (node (node (lf 12819095703) (lf 14227914796) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 1144031967324389462) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 882790196339834906) (lf 811091) (lf 811091)) (lf 13691043851))) (node (node (node (lf 40133852209157) (lf 1116976278525083672) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318121808009) (lf 128657491050548) (lf 97318121808009) (lf 97318121808009)) (node (lf 972894631594852500) (lf 5682227753418909384712) (lf 972894631594852500) (lf 972894631594852500)) (lf 3309863)) (node (node (lf 11879456905) (lf 9150611964845915668504) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1053965470321688630) (lf 12282388643) (lf 12282388643)) (node (lf 1144034166482518174) (lf 6051198665889813790732) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3342697)) (node (node (lf 48930482233353) (lf 1144030864859971624) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 139646433280072) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 6272631656766815633428) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 13691346988)) (node (node (lf 2886000675) (lf 1144050653250650156) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 1144039663905783908) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800663) (lf 891800694129475616) (lf 8523800663) (lf 8523800663)) (lf 117654589980683))) (node (node (node (lf 221195) (lf 123155503333400) (lf 221195) (lf 221195)) (node (lf 128654337392778) (lf 136347495743540) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430036119) (lf 7305586267904576503816) (lf 14430036119) (lf 14430036119)) (lf 3178809)) (node (node (lf 12013756563) (lf 1116985074618040360) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 15034056762) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 6051225687487578062860) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 972861642219094152) (lf 1080956277062680616) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276964839618) (lf 1053959974239944790) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574823) (lf 1071938082557460500) (lf 69826572574823) (lf 69826572574823)) (lf 15033491508)) (node (node (lf 88255274414891845003001860) (lf 14630207540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7449747535) (lf 1080987070233444438) (lf 7449747535) (lf 7449747535)) (node (lf 16712122584) (lf 972867686445547556) (lf 16712122584) (lf 16712122584)) (lf 131948912361483))))))
set_option maxRecDepth 524288 in
private def p31014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f602b813c8287015c0a1414580ae051203cc05500f1024e0428092812b021404a414180ae050209fc057027d0636043818c8317021c0c5439b80b60e6a1cec05b07390e5e1b083969cf700fc73d4e4f80b2393a7c7c03901aa3bb27c6c2b71e413d661e18f589f1713e40174f8981ae024604280909f0f015c0d9816b02793e1606782be8cdb0bac32d46638cda198a799c1ad00a20bc47994399803e00ac1cc4f83836e138c0eb439f80b60e7a7c0c1b709bd3b5e11d8ed69e87136c26e8f41888e12ca34bc6c10d2d3b5e0658f428cb70a7c02881ad1e82196c76b4f7f8356197e177865e8cb7196c37f86948d671a643594ea3807a3a8a7bec40d07e53dee04381bd1ee101d602a80749ce700f47394f798366030a774c4191eb508260f0820884eb3ba413a4e5d811239727bbc03f1cc91a8e02886a29eeb037477646358a6210ea039c05500e5029631a80a480e7125c0394f7381ce10240614f7181ce3dbe20580c29edb169420f4f6b81023c5a7b4c69f0c493cb679681c69ecf0d5c7a44f65809a057411f8063000a085277acef501493d8e14c8ed69ec3039c77d4f5f8d421abe38686ae9df7022415280c287cb022c1f246a385d60872319c0a51df60492317c0a50c5e18cc38586ff0c4a1a8c032800707193d7606c8f5a87cf022c1f34f5b80b20a9c0614f5980d63c6678c81c69ea706b403f8f529eaf102c26f4f5585e2197a7a9c0ef1ea30bc478b4b638af62d8a7a7c04d075a0e3a7a6c0a50c66189c03346398c7202927a5c04d029a04927a4c55d079d186602686189e8f18bc0524f459db2085a7a1c1530cbd3d0619383329e07189c3374ee7829a032411d82930cbf013478186c10cbe085400780051dcd3c0e026862b0c8a3c0a77acef504353cfe155859c9e7b015c0e08475027d1aa634c86a89e77078c10246318c62029279cc2ab0b613cde0238f3583c20812799c0ef024509c619382708df3016437c4f31810209c2797c7150d171c3c3454f2d9dfa194277cc08501b23be2795c1d309d1186e30d86bc8df30a9c37c47058e0e1c1231bc63701493ca611183029e4f0b74198832a9e4b035c77947118e261c4475f4f2382d601da790c40d01853c7e01d80768c3b035430e4ed1815602c47684ee9814a3ba43314f1d83be147410e4f1b8dfe196a78cc6510c4f1bfc3134f17809e029477d812a8d131c4c3444f15817e0d12789c6630cda0b0a788ced505853c1e72a86c49dc314142e18ee10d893be602180909deb3be432d465780a23c1a30ec0850072024230dc0a50c3a18e230bc6570cbe185c30d86250d4e3bd2787c63301491866052862f0c66185c30c86250d463bd677a80669e1b1bfc3514f0b8cbe1b043534f098822137a783c1df042d3c160a98ed282e300ec0b84641809e032c1288153014a18bc31986170c3218943208f0380c6000c091466d8e1a19b2780c08b080e030a77fcefb01493bde77b80a49dfb1bfc3204efb8c823be637f86329def18d474881228ce7186c3394ef5800e0e3a779c0851da118f6385863c9de3013c01980c9029a3b4e03180a51da61892325c6ed0c953b8e77186569ddf06ac0914eed80aa01ca775c70b0cad01c602a80708c931c34324469f8e161a7a774c70d0c61063e043818e8c87190c376865c9dcf048c0318ee58c7a3b8e38586248c771c3431d4ee18e261bf2107c089041d3a2e0458e8a9dbf186c32f4edd85660c1a76dc7150dc71c3c3714ed98cbe029430d8636841f0abc13e4207840e006c1074ed783be085276ac0a50cd63b4e385862e9da301040484ecf815602b41a246f983c2089203bc05500ed188631086f89d9b17543048e579cae17e2379c01d005a0812311c03f1cd5187e38887170c46187c37986d50b5608e42904ecb88360fba0c8c08703213b262dc840d0b393b1e2f8813505be0c120f6c4910bfd07ae0f581ed0ba13b1603781809d8704d41834ec18bae14d42fc4ebf8baa182a33bc70f0ced3af62f585fe9d773a340174eb98bc2182a75bc42f0b6d3ad62f386148d7f1c4c35f46798e0e19e2759c2d5059a030a27ec029005613f2758c2af04f13abe156827a9d5b0ddc1f74eab87b60fba21dc6070b521c4438986f2886710cc057843a9d53006401583809d4f078c13c4ea588fe11e40814ea380aa037c12f80709d4303d40874e9f8116103c1b083e682cb059474ec0f1021d3a6e74d8cd10756333274dce9519a60ebc6654e998cae1c2c33546938e161a4a74bc0af017e075a74ac3c10752333a749c05b073105c602a80dd02e201ca748c6ed0c853a3e05a80bb005d3a360f281e70ba10e5e02d840f072d3a2e20883e69d13179c2f484d49cf301540728e789d0f16c42dc8e8585563a0e20c80c29d0303dc2284e7f836e135a73ec0dd036605ac0eb4e7b81ba015473cc17700e539de2f385fe9ceb102c21c4e7380aa037c12f80749ce30aac2cd4e6381160d6c7314e6f8812136602d83590731135626c80bf09a939b620484389cd7015407080749cd306dc272840b09b5399e02a84090731399602a80e100e5398e1f4840707c1398620483969cbf11ec236817c9cbb0ac413e4e5b83d209e272cc7030d8f1c3c3634e578e02395638987109ca712842ff418d82020632728c443088a00ba727c1e9055a08b2726cac7090e2a6a1e4c38b0791) (ReplayFast.packedGroup 6 0x3cc282bc4050a2e0e3a82ac0c1015e414e1139041803601d2815c5a5058940860dc80f90289407e2389017882a0e723b2c40f0ec93bfe0d38eff0251386e137857d1c353b867709017123214fc53b50178a9214ec4884ee19512245c2a18a74900b1284301480189da14123fbc5210fe31b4436247df89da3b8208cc5eb0bf9044e08c801902251cfe2be860880fb1cfc03e88008f9b172c286407d8fe21f3424d807c8f7f110422d47b385623a9a3b2c3611d2501f603e87b30b8e116c3e6407d80fa1d923c2c503070f1b24372407d8fbe1efc3e6836b020a0ddc3fb878500fa02040fd828b0cce19e436482e70b82141a1bfc37f003a0e1a3ffc35b07011f7e3ef87cc8fcb17a42ff47df88ba171c3d9c73f0bfe200239fc73f0f9a1f94242845d087e1ecc24387de8ffb110422e47e5a0a61fdc3f28703203e20142ea902a8fcb414c3fb86e30fca405c3fe47e58fca1ffc3f890530fee1cfc80f88050baa40843df87cd1d560f6c82a837907e611743d984850a8202442fc80d90e0216dc72a90408fff1fc43df90530fee1ffc29d86c70e7e407c3e6905508c20dac28184eb0fca0f6c2ba856f056212dc2cd505588821f92829c73f0f7e1f9482687cca0a31104230504f8baa13cc1ed90410add4136220904b86ee1182824c26309e60ad42ce50478be20c12822c2d10b65410e21f845ea08315e4303503f8b96143c286804b06ba0e0281ec43f08b940ee215903985a216e239fc73f0f9940d61ed84b28e7f1f9422087f10f7e40d43fb837708b6127439f831d0f0940ae81585f8a06b1fc481a87e5203e20142ea87b30a8217e424384b50fbd40d63df87e50882020c03e80810e0619943718765051607cc81a83db0ffa405c2b287f709d640de1bb8512a06b1fc43f284b3097640ce079818aa06310ac274502f8be204d4182502d89e615ba815c5410f6540a627b802e8d3b1a7435b502789ee13d401750258376062a811c58d0185407e80f87f0a04310ac3df501f89721f9280ec36b07dd406e279850ea0330b6c19650178106020480850158e0a1b92809c40b0862030a808c4ef0ac9403e02886a71e1a3b7c787800b042d403604184030d85402e04280d70185402600c8204a00f0f941f3835b07ed40161ab83b320070e3c7b48066a00306dc0728f6e9fff00d40658255077e019a7fec035074e0e3c7fdcf6900c93fe601c80929fef0aac2d7840d0b2d3fd607c8f86895f06e407c818a831b12bc0c64ff38b42145c2c14ff189ae3fbe2f686149fdb0bb40914feb827a051423a81829fd30f042fb855684e70a040ee82729fcf0b5c06084369f1713ec7c54fe585e20cca7f1c36506c617427f0c6a9071909d6040829b064e09d27efcee3042d3cce1788f330c8608527eec23f1ec53f6e7ac83809fb310247494fd7887e116a7eac5c50bf93f4e20b8e929fa303647794fcf80ae06fc0614fcd89e614327e5c5850ae53f261758f629ef3015c7bc4fc78552070c7b84e8383863a0a7e2c0df1dd93f0e2c380c29f8303c40a24fbf80960e027c6c1bf00ae3e327dec03d00e93eee00c8eec9f73085c009838e9f5b10647d64fb785fa0bd42e84fb5852614642d185829d070adc7414faf882a3eba7d9c4f30ae93ec61778eef0c86086a7d7c47f07393eb63098f9c9f570bbc7774fa988fe0e7a7d3c3591f4b11c41cf4fa3805a0e0a7cfc6c30c7218943548f9e9f433e6c3154f9f80ce001c1c6436f842e196434e836e9f3b0adc2cd4f9b8ce60b127ccc359073d3e5e746820c9f2b189c0334f93882e13627c8c2b71e27105c061427385223c4c1394f7385de3d8c3218eee9ecf00f47ba4f659dca018a7acc35f06ba17427a9c0631dca3bba7a7c0e508693d2e01e8eec9e9305347774f4781b602427a2c0431f110c2609f85f106050c0618085c906113c762fb83229deb01347ac4ef180a23d12773c0511de93a5601d8eec8e2703247b2461780a6185a387c1a71de109c604082708e1b0a54162470b81063d22383c0831ecd1bfe14f8f528dfb014c78e46fb80b63dca378c1a71e951bbe0d38ee68ddb0ff47a746eb87863a52033c04d00cd018e026806280d301340344065809a0192035c04d00d50856028821484e70204139418780fe061a1c8c05307210e3e029838e871b014c1c6439580a60e521c9c053072508660288218843b014410e421780a2085a10dc051043504ae027812a824b013c0924127809e049a094c04f0251048e0278122879b020c1e643cf81060f3a36ac7070da91b2638386c88ccb1c3c33246db8dfe1b6a341c6ff0d051b0e3858f468d5b1c2c375469b8e161ab2348c69b0d2119f634d867c8cd31a6c33446ab8d861aaa373c6fb0dcd1b5e37d86d68d971bec36545c38e26170a370c7130dc11b4638986d08d331a6437846df8d321b7a35ec6990d791b0636086ee8dbb1b0436e46878d821a1a342c6ed0d09194e37686528d3b1c3434e46558e1a19522e1c6fd0b850cce19381ad05360cca7b1c0511ec53bbe077804f1ddd07b62f481ec9d5f02247574eb181123ac2750c0471d413a9e0448ea69cc3016c7304e6d81c239b21f0c08b07c1025e0428096844b016411243e381160f8a116c059045908a602c8228844f0164113422b80b208aa13cc08904f109ee044827a84fb022413e4e5b8112396a13fc08904fd)) (q (ReplayFast.packedGroup 6 0x3042ca47f789da20042bf87f6a1d3011404850e7807e3bb284ac51d212943160ed90c4a1cb12c40c850e3834e033c3194d0b833a064c68550e187d2398c3fe8380a1bf437c1dc83bf1c81437e71883c51c6943760d78d14a1b702dc00f818aa1b3143486bc5cb08c1435625584a921a710fc23050c187564302868c01f002a045c24e810e8c370bc437744218c361082867c57f0a3d4336065823b05261b0c31986250006018a865c3b1075a0ecc72450c983be3bc232bc2990cad41f62f8907ca18f00441ca50c584624272234c4690a3d430e86183c3078a390a861ce3f078e3902860c3a5198542fe2e585c5090532e665c8caaa17b1abc32c4db389da140a68ac29f1ea9341e6838db303323452683c19d0326341a85dc43f209532262ea860698e30f6c2b74c6f86ae0f32630c11702f1317e62f8c7118ba06546374c5f98be31840cc8c8898bf06740c98c5ea17307ec28450038026001480150b580ae015485a4ffd86a63ff285bc5e900b6015c21f848298f7055c63d50b59a7642d40ac8c6d829e31b285ac0571a760154859cc7b029631c2088c01f002a044269dc15d02b6054c69d50b1843a190c09550af868a0d3a856d0a5017602dc855c5fd0bd2137265cc23119711dde3bb872ea1531cf4395838b0e65429e85390a90e420c3439250a9861e0c4c3a450a78e521d3418c8770a14b179c2fe50a380b2428c128824b1bd5428e02c8055194a091464d46a180b2015c19d830083ff076c35086a70caa3b7c36e81ff04320c442aa50a18c521a941d6838d000e019284fc239058942761498ef08cbf054c32f46178c2e085a84dc47702de04fa84cc35307460e3284bc1db212b0a8410b4f959f2a1ae2849c03f00ed3a3e7478e92a1230fb4847c35b07c142362f78614a113094c1624fdf835603bc0954e1b835e03b40a58fec9c1b0da42e84e03853208726cac049070536460d7812a9a0b0df402385129a07104c2b3836907c533de51e810711591dde0838776901b015c09f80230185202602c8227004a030a3ffc5d70bf11fb621f87e78be217423ebc4ef0a051f4e0da905c8fa3157c76d86068f6717542fc47a189e63ecc3d9856e8f3f0f6c1fa479b8a1e143402587fe8f2b15f43c7c4ef0f0a157a3b9c57b09e2157a3b7c49d0ff91da602280968ecf1b2437b4761893e17fa3adcfdf00cd16662cc875b0f461dcc3c7475b8b321d6c3ca475d8bd217f23adc60309361e822ccc75d0fa616643cf875b0ec217fc3f287670ed11d8624d87608ecf156c68180b5016602c42f387670b3a0d143b78581066236541778e0c8eb71e7c681879b0eb609bc3e887e50bfe126c3eb47e58116022468247d78046005c25081110f8e340c05980b109720d1427188088fa31f9c69c87d08f370cc43f2879b09721f5a3f2cd39093639dc3f6479b865e1e7c3f685e70f36138c2ff475b8f3e340c05980b101121d6c1a285e7097217fc24d87c68eb7380c1778d908b331f4c3ae875b016a02cc05880890eda1f0c802880b0fd634e425c8cf7068a20342cc908d100d1f4e3ad87f50f2b1e543f147b9816a02c426b47959e821e523cfc0b3004a08b23cdc023002e202408b810f0f33127c30147958bfa02d405885e709b91e4615d828c8ebb1e643ad879f0f221d7224ac4950fc91e4605a80b10116008c00b8089010e1e5469c84b5097212cc2e385cb0bfe128483d81110aea1e6a3adc75b0f2234e43ca475b8eb634e4844475b8eb602cc058908f0f961f1c25c83450fae0cc43e990050f711f4e3eb855b016a02cc04487d30b32386a847c7d10f7233de04580891f660214013801719ed42361988e1a9a0b17142ba475b8eba0c443ad4cf7870a0fd2404c8091a0a0c9c67b467b8d9619ea845c48f207942166a7819519bd33de042808719ee3412802c08b010a360621583f29a8b13bc282479b901209bc3cd4d1184de20223cdc0b301621f9c25c83450f363412404c089101234440ca81991aa5344640480850112338c0c98d109a73022c0438441096533de6a282f11a7236040ce8cf69b6310fc249845c9a8b02140438dad1a8606746804d038162008c0a2813d211635146814daf84de0cb42b0868f8dce1a3a6a2c02301623d040a24d03a1061faa404c0850112021c6818daf033a35123cdc79b066220223f6c7ed06621e526aac4012009344e04580891f95341604280871a0a42146aa81991a2534166828db0a117008c05881451e821e54844c3110ef93d0604580871e8134260ce81931a11421e045808507e5351e2c285b68ee70c443b94d059a8e06746825085832606546734d1983323462841c5e9093217fa840c2ad03d2089a83fcee5024516fe15381e104b2089a234c5bb0b7e11a283ec135087e116c241841509b107be0f781f10ba13d7e2008357072a3d7c1e7507b89c6137283cc40306ae14741ca50778a3a0e4a83ac5dd0c1141ce0719071836a030a837c0e320db06dc061506b882e0e72834c2a51d4d41968328cb9047e381a833c0dd007a01c2832c2530472094465550638a8214ec5ad4b558a5e14d42948b548e231c443804365889211f41b285d0a0c316ac31087089ff73fec1c6415599e2055466c505f81ca035c6774d9b87860ee46cd505d81120abc061505b81da03bc66d4633809e18ca82cc04b005d3cc614882bf0cc6) (ReplayFast.packedGroup 6 0x2ee64dc848713552cd659a8487177148be5de88b309122ce2916c30d24570c3c415522986222a52913c5dd181548961e58564a44707ec0fc88fea4430fec210521f86b20e6a2afc4ef0abd48761348f4b04c5486e2958c52a0c315f483087b2a26f15ec89b51458d8e4512902d2050519482e27781fb05b2482a90cc0af09bd46462168425018544ae8958a6690df464443789eea3230c448c85217959e0c4452d5215862e212a788c5a71e21484e5258487142948461b88460a2b3456448d520f862e21724d4c9a9133924d648d831112693b0e2f88ec2a2bb4574903520d8bf239646a251b7a36e2b32905c5c30d8a3512904d111120d1b9e373920789de1582902c6690d9d480e0fb88109e27016c7895201805a11428ffc52b100147f67f1839ea3f7120c20a84daa3f314340258204a3ef02bc26e51f5817e10d2765c3cb1d9547ce15e85aaa3e311242e8501d879640728f7c5fd0c0617a42524b418bba2d028c0d181096547b620883e2a3d7006c016838092b7256c29a8537127947a6101851492b72ccc2a6895aa3cf13dc1008512a3cb0c6c49f51e38622248a494c3111251478620884dc976b2ed45e98487165d477e21783f2a3bb0c443cb51db8baa176c2eb8aeea3b3015402c8268a3af13c42bd8560a3ab151c2988a7ea3a70cbc1a751d185760d3a8e7ca830a8e286a8e6c4a908b5472e2be8e56967b106473f48b99172122c2468b3c9173222424388b8a39302bc26b515fa2be0fd2898c08d2261471e188831d10e547161bb91c386b60f8a8e0c30f15c546fe2be8c88a3530c448d44845863a21128dec31d10f146ee1888ad4a373171c22985faa36f0c3c46251b5881a10e28d9c417073d46c61888ad8a35f0c7443551ad86222b928d5ce8d040946a618e886ca34f0da428651a58716433a8d1c2cb04c146860fd81f911f9467e2e082e6a33b03642db478589de45d429487849e2b030478a486f863a21ba495c311063624aa364ce590bf1141e33c86c905ce464c2835195888246528cdc3111551466627b82010a1d465e79283f6a32b116c3fe835b1b29464e1b5810508c141d6220804b008e118276dc58122ea3b6c83a5129a2ea14a4894518da2ea3b6c8c65191862e215a8c7c10505cd46362c085dd0c0d462e488831513dd26a618889a8a2d73ce48b551898dba1a9a8c3c7090dae147a8c2ca770a5629fa8c1c4f10b0244da79fcf3f0b6140a628a850f06f640a279ccf390b713cfe79f85b8a303171c2fe517f85a216da8bec42b0b6145ee16982cb018545e620d85790b6d45de02180969c1b0d9c706517589e216042af51738702144a8b8ce590f6544f6203913ca2df101c1f1516d86c2103c1f1516b882616728b4c3e9080e116c221844107cd459e05783e6a2cb153429a89788ee71dcc80a9150a2c70c4418d8930925f0c6c497516190c20c5c4fb515f87ce101c1fb511b811600bc087911aa2bb1b9436487d681e703cc087515b8056007408a5159863e21828abc36907cd45562f78302a2a70da41ad850ca2a314bc3ff514f8a8e17e28a6c57f0a5e3b328a5c0e50871452629d85aaa28f1b8c8a2c6f50b512fa62ee857f0c0d08c688f85ab046214825f0cbe90afe2f828a1c57d0b022f8a74dc44b0ba11bae74d86eaa2830c544f6513f884e44f620985b6a20f441c0c0513b863a0c6c41351398af62f9a89bc38b0a3d44d63728564a2671ecc2fc85d914ad44c620d83f688d7046c235512f8afa3b32373c6e70e321822896c57f20e944ae1888ada9dff013c77f5129a02a1ffa893c315108d4496188831d0636204a382c7050bf13fae0e08fea84eb06b413a4f7f847e3dfa77ac0cd1de91fde29387f6a19f177486750a1819a428284fc295213d197e11f865ea1130a54844502b81a640aa83ec49320f93fce2028ff29e670a7c7994ed785263b5a891c0e11d292d8e20d8b62a1830ecc8605077880a41da831c52920c541ce1549072a0f706dc83d4fed835e3fb2138c29b04e11c36067870c8e0f100438346fd853a1bf279ac25b1e690f361fd83cca24305dc87850ed837a43b2872c1bd21c9447e2938800a23b0abc75350b7892242da0c6c1bd0319396e1568e5a87cb0f941f1844122370d6c23051198a3a185a88bc4190562030a7d3c4151f4d44560fd828a8bff126c2ff511386764232888c52d03ee2002887c2a7045518be3178001001a3fea114c1e10451400e8018218a21b053468a510b8b9e0c1a79ac03d1e691be612c86f8a2130d4c1c8510782863f040c1510581b6025230bd0030c2d440e0ed82330429380e20c81c30c26136a6dbc1df1c05346602381169a17342c68c8db6a203178c2ec85df18a9432e29e85310a8e31225b1c3ad21bd2d7e8658b6316bd432e2bf857d16b114ce299852f0a92250a299c9470a662d72861c8910a5e223274dd0c31d351bae8618cd30dd63352861d0cb218543fe293853d0a762d725aacb5716aa2d4a87ec0a301420854321c643025143ee1d7851b043219743308e910d5204a40508392a1f3076c14f82149ff303547fc50f7837a40ca72bc5d51cae181a87ac3591cc121e643c8861062223d21e6c35507993abe0f48eaea1e70a7c1758ee6a1e3037403c50ef82ba0324031436d806e0edc280836ca1db104425884daa1d713e41ec856e8b2b078411645938b26))) (q (q (ReplayFast.packedGroup 6 0x4c4c26f83372119355e28d851d1afd350e6a18cea92f725ec6704d5197721db26a6c0e11cc2009c00e80c300ea0cdc95a4d4999e235340ca8d5a9a87355c0ca8d4892f7350c0ca8d508a7714ec99b497992fa24640fd88fe8a9307d40fb8a768a77152429d897b0a5e25e229dc5290a7625fa2a4c5370a8615246235337a66e251c4be853d130d4cde99b8b650a8a313299bc54b0a654cd63fd876d03f61e3298fc033263d4cce12a806aa66300cc032532f829e05740b08c82a65b00a4758532b8052043a993c4f3264d4ca691c810ea64f4a247b85325a06612ca991c1ef04f135e66bc83ad1aed4c86222813e9e0707bc75842bf9e060afa98fc24700c54c7632981c6a63702ac05f8436a63312740c1531781fa05128e1c40723854c3600c930ca62b06f40c553138382050a636c159038a34ec63653119a72137a987c2f9069d3b5614b8ed520553cc60ee82811e614c360158382a617069c7968122a6130a4416247c985de1f22983c0e100f14c167c380191e454c0e0f482ad04494a0607c9280a603050c0a080ab1f754bfe28c90970cc21b7c2a941ff8a3607fc1c752fda01e0e3c97dc00d00263bc297cc35b23d923be5f688ef093a30fa97bc5a9079a157a97ac0f102814bce15a822aa5e30aec2d652ef826a060220fc3fb083d4bb6025820ca5d7175c2c0860686d3172c259836923d94ba620883e0a28b15f48a28d448ecf16a43b38502a29315fc88f876722911fde3fb82eb1e0d4b9e286925507d23492972c5870ae14b8e0e492e186720d3a765c6d70e311dce7658772a0930b442dc85b30a1e103482452df8896120a7eece7d04d13c1e8968f07223d187e278857d0baa187c8df4f6d8096347a7a6c0d31ed9386e0268f4c8c770bbc7ee410987fa119c84c40ed9c3603b431f863b02113dbe070805503863dba96ec089055a030a96dc40106ae0e320f8c27d04f207c42b752d981f2439296bc0e109c2492296ac4f30ae14b4e2c285b2a3bb16142b847db893e39da05bc0b723ba1f6c35087708fb702dc8ee8725062e1f6a8eec6a10fe64b4c18791dca5a742b43ce52d18196019a3c9c30f0f254b3e187879ca3bb42b43a14e0980b2015c18047f386220c74394432b85b60caa05dc55b0b2d02de05d80b709b91f6e856878a8f930bb47044797874e38e23bfc34d04d11ce685687f30f2e1f6c3bf87390be2477239cd0ad0fe61ce43bf85cf00b2015c18391dc8e731dfc3cb87db00b6015c24187c90f2e1f6c85687f309260c7439c52cd8e1217e22e1c2db0b851e5e85687f30f2e0c443bf479780b2015c3cb83010f2e119405d80b706761372118c4ed0e2a1c5c38c86c70daa188411852cba1ae144a964c1c306894b1e0f7827a8fef17743fb502b852e40aa76bc2ef1dad4b162f58e52a1f7119c87d41ff849a07fa77bc04f1ded4b0e17590f8a1130a5431b8673211142861dc803500c93fee0a690a1075a3a44378801100063fea960c03d1d754afe2ec848b0bf10e060248380a57b039479052bb893a1172811c58b20454ae6155906ea56f0cfc19e80c2a56b0b241a747118e221eca959d2b3063a0c7c48452b3909e0c6c40d52b1810a022c1fa52af810e022c2594fd98eca3f641f752ad827249a424152aba4963a6a7a1c087011602c47a152a9825a0c1a953c2b50b654a962e385c902054a8e1bb850ca5430dec8f4529f89ea0dd4286529d9a3e12ca94dc5150a1e13d41c0529986fa47a294bc30104b2143c94ac5cd0b8a0c123d4c48b091a1ea2913c5d5244d3496279879b1a4949de0378268a3e311042228190a2e713dc8b951018be247c2606d101181949d62c492890b6d499e02382049c2b26048c689849beb0e2c6094def86ea110c2304d25a4ce49da68fc08b24e9346e68d8e151a4a0a146fa4d1b9a360a041438d1e9a37346c1418deea527492c3f3529188161372947ca0b15022a1c4ce84f104de1592946c2a504f91f9e22387e6a517454c1f15289854a0aac2b85287854a09e2942c26f065147d605591f4a507493c9265281837204fa929c4f30a1e494c93fc04b0a1949f60f1827ea3f317340f291f8a4f70c4c93cc31913e940260149008a4eb0d6c0175159a4ea456293bd02d09e649548b9c01b005a45ca93ac31b063a20b21b3c36707c149ce230908b08c6171c2e784451ca212740f09271860e0c0c0df813ea43302ac90c5227a202489a937c1351d86411c936c2b3044d47868f084b2a4d70adc2ce5269882a3a4a92cd25913bd499e279902d0aea078c92a5265864e2052184c3090601498e8f684b2a49b16e492685b2a4c30d64747525f84fe4954816525d860e496e07e85d0941328241378a84a4b331641378b18a4af11b42398e8c9d3717c474d52558aea162413c525389e615d479d850ea4970b7c925525183820602097c12f02f1493e05680af0b3949362068434a4970b840175249881610d2923c2b5044d433602890cca48b17c422582e10ba1490e48985351209490609a8300a47f173c181523da3b617e291dc2e30ba118be029862ea46b380c91a5065a0ca095c1298241194948e607a80f70ba148de1708302923727dc18a891aa46b0704180427583be09d2606c5d7181948ce2be843aa00f294c2438a1c87a30fcc80383d11d1548c624688a6935b48c44d6848d106d48c6243848b1061) (ReplayFast.packedGroup 6 0x1bfc8378ddf0fc60b9406182d309221ca4708815d047e206a248c49b092213723e4c3db24311bfe00b802726fa31941c242e5822203b466790df015606dc0de8dc31bbe06548748d3081db044472085b10b0e16e43f180df01da0b4403c40ed9ce603b471a85fd0c0617a426d84a109ba06f464640ed828e37ec1da80371c8605bc250849902ea368c26e8d7703860b940768e2a822316c42c38f390b7202e43f1807b20de044406f80c3037a1f246348c8d1d563fe437f4c8d9ce6406c2fe86030b8e127c81a837e98d3136c30147c981be3bb401f8f8f0dff1f2437f8ddb076e37523e4cdc1076e36ea37fc6ff076e065469746ff832a34a226dc4a109321352088c0b90b62161c79c85b900f641bc3f1859f0dd604446658c93076e034466087c909b6125424d921909be1ca474181a3038206f46538cbb26ae323414f807f18d242449108cc889b7034426d84d5037a12446468729194e1bfc1fd8cc9212231a60ca8c688f931f24403c5b10b7202e424d84bb1d0e03644038c7587b6340c395480787e60dfc3d0901a8f931f8c2dc85b11e72161c05c906f19261f240de90aa8f9332348c083db1a061cac22c819318e91cae3cd837e8dff136c26a8e03038206f42328cbb18fe1bfc6464111817216c42c38f390b7201ec83783c51bb6437c3f181110e56124422c84dd1ae606f40c98dc08e5702e42d885871e7216e403d906f1bb61ca470782430e56201c1c2802d0f91201e02480451ae6067469747c9870a0d7c1ad92548e5716e479c85b10e52383c05c858720de376c06487e32036012c39587c905a6030c0ae81c11b3e3a0c0d18d151c511f26102901a8e57406c10091eb24ae494c1ed84d4822302e42d885871e7216e403d906f078a376c86f849b0222383c394c5bf20360464116801b005a0e12088c4a1092a0f1412180c91e721f8c0ae85fd0bd64c4c9648d9f21ba38a205cc7e300aa015c02c805b017242b424a88070e561bac24d84a10232044427192c9216a42a439487c91b4631fc1e28d9e8e5742b43958cad8936180a395c8070b7242b430184a10e560444405c34d2169201e85687e989c2180a3f1ce771a2616149b185b109c242b2132c22d04c91f3e0e9834e80f71f8c69c807b0f9e14d43d347e38fc601ec3f485470f55200e6858d488fc71eec80287e28f6f0ddc95846e981a63cc233cc34d0b7101ee03d80270046005c0128e8e818f0a141418d6080f701ec063880b0eda1e343d182db00ba005c01288030f6e0b4413581f3041a4df482288070af213c41378daf0ac21b9437486790cd20b9c0cc828a8f6f202c3db4ca38766437a063c80b018d32768428d40991734346d581991a9d319605a80b11a72126c24884d6901704642cc471f848609541278dea818f01ec12b875880f702cc0128599193a01ec11381190eb2328c6bf407b8b3204649c48c9d0eda200c9be88070e3e02d4059808b010a01ec04480870f4609bc4058c8b18ca32cc6588cad018e145c2008cb70b3a165c657859f035a4222405d389193a1db49be88070b321e8c1378803016a02cc04280891a0e096c6a18597101615ec70c8d23050e37ca6a1d0490a1e14542dc85ef067617347bb834f02d60c12683d389193a1db49be88070b321e8c13780b50166341c82285b90b3a0cec1a7830109ca39f2683c80327124df440380b5016602242cb880b0af6388428d8e04993b37a49c485991a0e04643b6880326fa201c044825904be350c64e4de9a712166408c850f0b964abc3f54d4384de1e8a3dbc803101614c43db4d078b3204646834d0f8332343a683d38926fa201c01280b3044e1e8c3b6826f0eda1d6400b8089004a08143c681f5048237a2651c017004a081264eccb10a36328a633cd071a85318e64e938f18c60a04633538f85060a1464f538b99be14046744caf811232bc3098cb6a71316649c4938b271b04643fd538b8b3214ac08c87b6a71304644014c9d98ca32741438cac9e8702d47a15387805a00ac17150d786ee435c81b5385805611349c1d31509654e0636487d6a6ff0fdc1f9836b07961e529bec08901163eca9bdc2ef26153e762098f9ca6f30f542b7537786222b9a9bac4171ef1447e18e88c29cb3396488f5373896239fa8d0c90f14ce07dc4c949cda34227340fa896ca6e30c6c411536988624da29b7c58d0b654db6165822304d14dae89b85b0a6d307442744ed581a63b529b3c2db065b09bc1965365a26e444a9b1c5851d6b16c475a85b2a21f4bcc88785b2a6c307dc6a2535f88e20e5a9aec44108ba4d6e87b84b29f47006c7d153598082025a8d4d1a910a94ae61bb845aa5574aac017513788324ae2703c531226d32e67038cb91941381e703823b046a37da703cded048e381a9abc04d26ad28164cb8a0504de29ea9abc04f00a631fa9aad31f048e0afa9a9d2e3067642341a781cf20454d4621f934f8be204d42414eb59f8e3ad29a6d08b091e4d2e024845aa6930cc416e8328a68f0b4c11353458a4e15fc2ee843aa68710ac1f7534185d64cfa680c19d0326340299fc29f04353c2e10d8f0b221148fe2e3923ea67b146c97e4db9810201fc6dc5119880a446299dc4850bee180c4a853398832165a99bc2b104f54ad6204839c9aff35fc129824d048237aa6bfcd7f046609147034d7f9bee08e46f64d5b8382)) (q (ReplayFast.packedGroup 6 0x36146de8cf50a2e415c2d086a70dba3fa42fb822f048209342a78ce119be13fc1044dbd81ba36141fe8d8b071e0e3428d846508ce338466c82b5036605ac20c880c9b1701ec06e80550d4e3b7c20c8dbd1b1633926dec055226d36ee1a58ce69b57034c2d3842282131ad467a84190d6a33d403d80dd00aa04243538edf1b1706dc061828f05620ad46718ce103be146c11e821682130d4c06e8d8507fa042484c838f19b2119428d81b302d6203415a8ce09b0b0eb41d483a118ba35ce6788e7b19d135862b58eae9a9f145c674938b074a415c2a9d1890aa5352609883049a87053c7774d3586aa17ec6744d2f81024322653cd3b05421474202803d01c233cc03e8ca7074a0ebc7768ce919e239ec0b78cdd19b2033c0d382ef1dcd329e67985a3007a34ec28e8405194e033c66e8e7919e217dc2ab86d90d3e3bac6974ca799e6168c1508d3b1a6a329a69dc23d19e534d628e84051e1a3c6c697c38f00264252696c0d3054208ec1d691189a570fa48e14d2980aa0384686ce831a1701ec6794d0788020ff46768cef01163dba67ec3e919d1160e67e8ce30cae198434c85830ab6157467684b11d3d33f620a81c300aa417406e8cdd034e12bc66c4cf98aba33263b28cec997f07640ef8ce3055e09ea654c5a3047a01ec1498fb507fe33bc654800503be338c1578f6f18ba3e840334ca98b46146411e82931952085a13ec5a30a3208f41498cbf0102002c6718217055e198413e86990ab6160a65fc2931de243140ef8cdf223a338a65ec47f072d1d6e000800b0eb532ee76b8cd8997333640aa8f54996f0d2467381ad035e336c96c8cd8996b339c1a48cdc99671ad46794cb1848e337a35ac2530a2e0eac1fe86b5071e3c3465846b587560ff435a8cb18d723d3235ac35319d2004c00385a5052e034c65882c30a2e0eac1fe86271e361b6c03382170aa6317467084ff007e32cc66f828119c63abc2ad8ff30d5a1ad47a64cb384b60822658c3ab07fa19d435e8f4c995f339414b85a5045e034c1d68cf31f3632ae353862b20ae001c0334ca99e36329e33782c4994b06fc6528143027a11d400c8cf107520ec46778e6518b9329664d8c5d02de33c41d78cf299370ecc6794c979ce608cc66f4c9588fe3982649c07b0b42168c6778ce505521bea648c51d06a610141ca4c8fa0661172646c0c32046102c2db4c7b85a616e4070826a98eb31d466283ad1c6d31d61d083a719a131b65e9847d965e1234455447988f211f40f54b41968208aa634cc69192e054c6c24c6982c631ea632cc65050a0a0467e4c6599f20a0c6c54b418b2a09aa403d24b208d1fa60668f95083d1f960a681288fc7069c23381288f4f0ff41d484228e53007474946b7883e157435b871f8d5e0f3a37fc049022d17ee01f807489b7136c6f682571935136e125824d195512668fc8206892327b44d181fb15b500e601c85fc82233d0c06140ef81fe062a05cccb902221c7c0778cb902221c7c64f403980721f8c3f480b8822332e4124824f046e3292077c23d193503b694485890b6502e62f485c708163a2426e91f5037a40d201cc603007216c42c385790b723ce405c80ed1f9a124424a849b0932044430387150d8e1e9c5998b31165a12ec06182d301dd12663f18b3a892303b401c87e30eba13547558b208223177c5a040ef9356444449e40ed8b62161c3f180ed037a42ac07681bd0dfe16c42c387e3092a201c26f40ed8dfe00e4076849b100e2cb2076c0ed1d1217f2076c0ef01da02e42d885871e7216e437f906f00721f8c8c08c7508b212440e085fd0bd6044442582e59a7631b485941118222218c18c82d1123d0446187830d05a2205a077c5b10fc6136c24f8c75230103b637f85b901721f8c07740398b7202e43f1860300721bfc07680ef81be00fc7438eed037a323426d40ed817216c42c38f390b720444076860300721bfc83782e501de0ecc1d58c95093206f464785fb08b2064c63b45fb8b62044407682e501de0eac1d98499037a323c0e18cbd0172161c79c85b90c0600e437f906f192a1ca4654851b053e09040a78fb089331d7479c85b10b0e180c01c86ff0172030c3f1849885cb17ec08880ed05ca0ecc1d58c8085cb17ec08880ed05ca0eb464245fb8b62180c01c86ff0b0e3ce405c87e3038211d424c80c281df02e42d885b9022203b430180390dfe0b941d680ef197e0b5474140ef85da02e42d885871e7216e408880ed0c0600e437f906f05ca0eb464c81a701a20ff42fe85eb029e3acc0de8c9100fe03bc77b829b053e32d47278caa85cb334c2d8860300721bfc2c380b90fc617f42f482e50156126690c880709b90b962d885871e7216e48378de302ba03247438e83038206f47168da71b8e0bb4077930a8073044407680392182024c71c83a719a5024e1d683a1198d00e62dc85b1022203b4301858701721f8c06f85fd0bd200e43f2907b1dda3a1c26d81bd1d56024c17240398b72037c79c8017007241bc74381bd05cb0b9424c83a11a5a37640ca8dbe8933371c6f181951a690b961d283ab1bae36f40ca8d2a8223407c80b847d0bf503b62d885871e7216e43f181111c8203b43758ccf21be033417281470942127c24c872909ba38440e081c3037a368c7158dc3053e3dfa172c111017216c42c38f390b7203b43758ccf21be) (ReplayFast.packedGroup 6 0x146c1d78cef0c4633a41b7816b19b2119c1778f0a86df33cc11e912119e20424677862319d20d4c1d7851b0526037403890670062337c9c581db06dd35ce06e8d7302ee01e26b9cce11d120d2c6b94e8999e233cc301834b19ce0bac12085f7126535ce02a83011e46005c89b420981ba3a7c03a82b3036a037402a822f04b6337c679807b1d12030c6758209081a33bc01bc037021235ca104c07b00aa08248008cee9d3f0acc0da8055002e00f401f8cdf19d23a7c117825d19ca33cc7448ceb06a600dc67792bd19ea168c6a74e9f8566006c1134e8980aa03740da807b056610540614e7d8b423fa2732c3bf1c873a4c1ac8ce89c6b119c0ab81289c5b105c06e805501120ac48364e2b80f6146c28c8ceb1f2233d2714ccd91f0e05ac7dd47d3819e337411c80d319de026c06280550cae086c10b8ce303b6022466f82eb05de339c66c87d31f1a102467a8ca719d5386619381869c2306bc02782f11c223c3c78b8f1b001e0872708c009001642c2707c1a70352336417c8ce69c0b03ec92d47e581be317401980e319ba039c67780c5015a069c0a68e0519c238441fd83fd1c1e33b46758227045a0e5c11782e908ca018c77287e49c23031406f8c5d01c633747028ce1029a069c0198081015e02b470c8ceb1c22089c116822f05d2018c3878625053618f4673812905e60bec23291fc9c33038c66e80df18ba05340d38081009a039c67780c5075a4cc4312862d0c4e1b0c35e8713053a339c67a8fad0b3e108a708c02d015e3a4a707c3fb07fa33b46758479072d38160d382990cbd37ce0a3814d1bd704f466c412781d600a408d808708ca0acc02c8227045a08bc1748deb19c637cc09386450ce63a0c7d680c50b3e4d1c9848ce49be733640ab814f02a633c466e869d18b937ae0dd82f3056607a413d85690fce3a6c0c84de98c7a393c17482f919b2054c0944de38cbe33826edc65d1d220bbc0944dd980aa037c0614d4385d20be46a18cd89baf0eb41d88cef09c233c26e3c07f1b790f360738cef018a33a485086250d360f326e1c3b304ae0e3c7b4806a9b7b062c66d4d8b8ad609ea389c08105363c3a34ac13100ae051c17483f905ea317434a8cf11b861c4c6758401080a36f46768cf519c2022c15a80c28e2704d41fc839c8d2b04d46e382f518ba0fe409a813100ae4ad46758401080a33b467a84e10d2a022c26e84d719c217bc25682f7056a17440618d030ace10bc99c42f582de0bd234ac05d0142028c1fc841b026a04b4098814705d2362c6738dd719ba060c27084dd0c0a0cd434a86271e361c4a6ebc0571ac2417c6de8cf09bab0a4c14c8ce51ec2338a6e0c40d0c26138426e4d8b826a04c402b83f9080210146768cf50116184c74184dd09c2370a17ac13502d637046778d8b19ce0bd417e8dd519d6101468382b719e937567f18e609b8304d46e04dc3826a370c0c180e11b8f37046774dc3a0be37061fe83fb19d636fe1cb8cec9b17362c07081829b17362c0c14dbd813a028c1fc83b1080210146768cf50116030c15882ab19c633940ef823b042a3b8c0354d8b826a04b4098805705d20fe46a68ceb080210146768cf50116030c15a82b1055633846718ce50472196c8728cda9ac305b479e47e39eb2416236ec059263e018c66f803103c200d40178f5919d11a9679e8cf08d3b05dc06e8f828d0f068c0d381a519b2336c0b7847501f204fa2a9c2f919c114060e0813e887705bc678441f8a3633ca1c6c0331aa90db682081ff815e00b423c839e8023078412d8226801b09140ff8ce102ae0044006809b013e028c14882970252338c67a8e910c524c7c62e836d19de0ea496d8d6119d9004602c86a50d523a443168fdf0fc6049c0948cdb19ba000c04c81af010e018c6738c5d056603747b78e8319e60824677400d83fe33840ab800d18ba032c1d8931f0c4a18f40938129002202841c6400d82ae107c1fe83a901a60e340068eff19ba0424679441f80b2055c677836d01421014200812919ea33b432282b50116341c34b86730d0e40046738cdd066a1c341918f1d0baa10ea1b6c485213233a401f8cf3075e4b6c1c68ced06a243820ffc15705260bbc0ff81db220633d487e865d0cc23bac74886a90c4a3f7c3f181270252336c66e8011000602640d78087071a018c6738d8518ba0adc7b78cee83ff0a5c2028d3b0a3a0bbc10d865d0cc23a4435490c7024d00de1a98d8507fa01ec10480370a02339406985a703fe146c67082b50aa6104c676841f0d3a0db22a9c0dd00aa41b22a7c0cd00cd07fe2a9838e806f08240848cf11cf633a41a9817701ba36141fe8ea319be4e2c01b81ff19c20974038801b248d08260848cf11cf633a41a9817719ea1ad42d08ce51d46362c66f410980aa153c674835302120824672803d19be1b7467a85a11b1709346a746dd80f644da2a7c07b01ba015401f8209001a004c1ab8ced0a9e362c20986dd0a36338415a906c8dbb03746c2805507fa0e4c232846719b206cc0b58f232502203489b8e83045e336c15a8ce519ce06b467080d32139153e01f84851b0a0ff467a85170bee153c1c9846508ce33640d9816b262604fc75e80fd08ba2f922a7c6b519ca168428b82090022037435286a71d221b747f4822f048209340388f2319c2337c0a38cd90df2119c17481268413)))) (q (q (q (ReplayFast.packedGroup 6 0x33640e2814d024a05ec34e412598ba3a7c064814d1ae633d473c81e119be00cc03186250c7a38a40d181bb0c8e416c0924d7398ba053406481a31c6a35cc76b8001000600cc77b8cdf052e0a74672906919c53b5e0a68e9f1ae603240d18ed700c6002483f4ed79cda013474f81a3019235cc7a98ed319b60a8c0dd8ce6997f32fc6794e9f9d3e3a22129c25319c93a7e11780ab017a414a744ccf304ae317273cc0bd044d32fe0e081c3036e336465f8cdc8d3b1a7462e81e1084607a46718e7919ba06c49328cda9cf30cbc67981c1197e3362736c15d19ba06cc730c15319b138d6202840319d64d7c6764e2d8c4a18f47f64e2b836e3372714ccbf19e535ce0e182ed19cd33e68408ce2997f317412b8ce705da31740648cbf19be00cc7a98cf88db33174673829501921b6466f93550502353e7278ce299f306f466d4cbf838a16fc1a74ca98b460b123e9ce6f19d11b660e286f9069d1a760e18ce68d333e64674469380b601ec061905d051e0acc1548ce319c233940ef8e2b042e198434c8cf91f69198e03a8c5c8c8f07a467181e119be11940168025004246cc675846719e21064741861303861f9483d8dc101d1180614887e519c90e3603d860119ce191c67180a301360a3c0738f5b0df610342038ceb19ea33b428b83570cc6317434993030df208bc1c68cde8d270be466c81531b85198e0f485548c030a5415186008c8f0a4414e860199ca33d4073840d1eb5155612e8551854e089a211c24b19bd0dbe1fe8033078a153c31686bd019a106467a85a108450b0672d8ce284e31684679420999d20d4c6a741dd84ba32cc6724129875636aa084c1db083e0862069c053001a33740d3814f07fa03440698ce105da0424796800d19ba069c02981230012416c0528087037a0a541518ce519ea037c7744109801a3374068814f034e4c72069c2ed03b608cc14f82150cba3c6c7488f0f0012048a01bc25d069d003667980d30412339c0948ceb03ba042412d8cdf006e33bc138800d19d24e2c1d282c119e239e400c85151f0e2a741768cd88583034c084825b19be04a4675827103ba33cc01b8cef0412339c03d80dd00aa38a417682c0801b034c084825d19ca096c66f812919d608246738e7b0db233c40b58cd905da119c0064271825233ac0ee8cf301a6042412d8cdf006e33bc03d805504464002084ccf3025233ac0ee912119e20ebc069820919ce04249828cd905da247a084ccf303ba448467885f7025233ac0848cef01a601ec02a82e904e2337c1608cd91e460bfc00d8601248e260428b8cf48583119c0068ce5054e4002138c2e9025233ac679912119e20424677862319d20d4c1d780d30412339c01e81e11e4633640d78e350c8e1aa482b924719e904a609481dd845e33cc06e824d1f7a337a094c0d319e601ec06e8129036605ac36c81dd19ca09741538f5b22421bec2078cf107e24cea0eec0dd19e601ec06981290aa233d42d1841506de034c12d8cdf0412339c14a81b319e601ec06e805501864b741118ce31fea0a040ee8cdb0582198c1384551856a4dd21b7c12902d643c2094c0d30412339c6798cd90d3a1054678812905da0dba094c0d300aa03740db8cf300f6030c15a8cf51eb63394147869d19e2082467386830cde19fc31e8693036e06bc1768157066a40ac094860519de119427284dc86df055c78e40d39d3e1544679807b00aa034c677836f19c60ac4800436f99c233cc3e98ceb0a3615440698cef0aaa33a41dd836f045e01ec02a9001017a0adc1558ce719ca3a24654865719b21984354910908ca050c94082e90cb6336a654c2f11ec6198435484672211034e2a88cf300f6037402a810919d6105c7168ce320da15441b7822f19c233cc15b82ab19ce339406985a705d6427c74c8f628fa7154420b836f19e601ec06e87d319b205ac7bc8f4b0556098a3e9c55101ba1f4c776801d1fa51f4e67085511c5a338c20b836f045e33cc03d81471d1233947b982ab19b606c46ec45558aa233cc2aa8cef02123e4c675455599e617dc67084850c0639bc675851b075e2d722a8ccf30aa239ec678855507820ebc356ccef0aaf39bc675455599e6154473d8cf10db217dc670816b19b20bbc1b78147007e33d428c822f0d5a337c0ed90970cc21b7c87d85570aaa33ac2cf85a109fe0d6467783851cc2422c73646d9807e3dd2356c5511cf633c46798ce119ea1464150836f045e097c67285a30d5915466798ce119ea1464150836f045e33a476b855119e20eec6b9825f19ca1ab62fb85570db23bac3569341042e1f4c6738cbf0ab632a22a8ccf51dae33a46798ce10a320dbc11781771dc6337c9c58d73212e0edc3308cef0dbe139c2a885f521a93b8e0bb8f669daf33a46798ce10a320dbc11785a319ca097c66f938b212e198436f8e7d1d3f1a746784e7d877617dc2aa436f99c203741b78cf500f23a7c6728cf30a320a840bb816b19e2336412085f705de086c33086df1dae188c73e8cee9daf146467483bb0aaa39cc9c54e9f99e61464150823d0b46448467890f102d633642fb82ef0436198436f8fe90aae33bc1dd862319d135ce66f938b25fd0dbe67080dd1ae633948908cf106de33ac7168ce300f23a260ef829319e608f40a3816b19b20bbc10a865d0d0a3c721b7ccf3047a448467882930212) (ReplayFast.packedGroup 6 0x33746a1871f0c7d0e360a981231d2218a464d806a854700c42df825d19be31746798417071a33ba14eccbf19d60a64051809b051e00a4151829719ce339414e8ced06ae08b417c8cd9044e097462e8cf302a6145c6e1429d85320a3c014822d0dbe0a74671856d052e33941518ce70532026c147802905d20b8417c82fb0ba233640808cdb044e16fc117825d19be317401981531ea532fe14c809f01360a3c0758029197e0ba41708d2919ce0be466c8d4d19ea0a7414b8ce319ca41a466f82270aaa08bc62e815300663d940914d4d99b200ac8d9844b024e040a694c2e10dbe00ac151829b19ea338c2b48e9b236532fe14c828f135f00a411646df85321b7c67a829d1d5e338a36fc41905320a3c00f8023005200c4061827b19c60a4467293470b2d0a66670829f19ce0a649968ce28ca70a8467a8031081a37522a9c04f00a2154c66c41c599ba0314672805d01d205340d382e90062094432981231d2218a403581c519e5194e075818b20b5105e117803119e601ec20b82cf1eb5105e20b836f19d519463148653035e05340e3464387fe0a8c787455784764b42138c0cd19c233ac0ed90950cc21af413887a687e303240af8064875f198477586a90c4a0e3c003806883fb33cc1b78cde819f102c07080cf19e2138421c8055006233cc03d80c303fa0b3467241fd99e607f420580e1019e33c42708439057616ca0fec05508160384018807b0186033c67884e10872003466e8687046e33ac15a82b12046338467184dd024a146c32b846508ea376c66c40cf81c2102c11b8ceb001a337402a803119e601ec1d780c307e2339406785571a520ad41588ce719c2338c0d481250a3607f432b455799ca33cc0708ceb19ea168c2ab86231f7a337c12482088aaf33cc6758cf50a2e339402a80e10062155c96e825b19c6337c14089ae8aaf33ac67a8ce519c2329c13143f180aa102c070803119e601ec0618ceb1eb60aac6708d57024a0b244a1423799e649a41b0835919d208dc1f8901f19de0edc00684e9164108de934802b082a003402a8031046e336423f8d4d028908de934835906c208dc070801d1dda003408d817c846f0fd496b421980620a3c14b8dd919c906c61788643267d049611b823d19be39cc67240739dbe36da018c12519c200c467780cd036231740068cdd0382070c0de8cd919ce416c178930b038233640d88c5d001a33740398ceb017e02ac0a381511dda33c400e8fa483730f1467940cd819a03446b94133847e185a039ce7d006233bc1fe812519c201440d181b719ba03440e181bd19ce336c82d829f05e201fc7878ef71e36051c0a68c5d024a33840558f4b00f2337c11790f8806304946708cf3048204cc0188ce5036231740928ce100e633640df8ce7258639cc66f407380e606c462e800d026600c46728cf3024a3384055811b05de05f47518cdf03b608642ab8109803a3bb2039c1330062339467981b118ba049467080bf015639cc66f92c303b6339c0df8cd905de085410c81090542155c6758cf5003a0e742d78073087104ce0d88c5d001a337432e8e91026633640a78d8a826733cc0d88c5d024a338405f80ab037e339c0dc8cf10ca2146c2ab8ceb003a0e740998eec8373049467081bf19ce06e466d81b118ba02ac05e816f1dda19b400d865584f2338a328c65d0d0a198467981b118ba049467086511eee051c1758f1c8ca306c462e803119ca39cc36f8e2b19e500c60d88c5d001a33740678cf3024a338411e81a30062051c65f86551c52339c0e386510d060bac9a0852f064538a60a3800d19ba033c0928ce1037e06ec66c905b26f519560a3800d19ba033c0d181fda63a1972018c0ab1c524c6c0928ce1052633cc11e81b118ba02f47bb8eed1e964e2c28a801b003a00c466f81db0aae085c32c865503fa0a04671827b07ea15ac67a85a3188d155e28d85569c53167c65fc12519c206c462e8cf3047a38a465f82bb04c538a60068cdd019e0494670829301563d2c0a382c50cde3bf46c5c1c31d3e339a65fc12519c233cc11e81b118ba02ac31180751f7a33a49c5801d0a2a25041d285579cce33aa0d8ccf3024a33841218557019233740d981b1036a336466d8ce705e239b47148f331d2200143148e788aaf04946708243024a33840d181c1038606dc66c855719cd1ab66c58cec8aaf443466e41258d5a049466e800d0366398462e41c5877e0ecc2ab41258d5a04940e28cbf18ba09740a78cd9037e0d3a65fc15d0d5b04943568ce504ba32fa065c0cf019635ce66e800d18b91ab6356866f0c4e35cc62e800d0576070c1a74e9f838206f466c905b1fd939f60e08cd88d5b32fc35681251d3e003412d8cdd19be353c14882811f0938ae674938b1cf932a614b8ca89ae733cc0928e9f1ae6339412c8cdf006639e26b9c6ad017a032c98f859519bd1ab60928d7318ba38ac12c8ce519e6032c76b86251ffe4ccc67483c507661ab276bc1251c560964174863d1c524b82715cd7318ba3a7c66f803319e639e471586249cf3018c03480cd077e0ecc67785578aae33a2715cd7319be317401982e91d3e068c31e8e2919ba032478c90ee9c5306cc0d88cd91dde336a160c0cb052a4d5414082c09ae70494006825d25c11a761ce8cea824b07040928e788c8f053c66e41258156006c03a8e2b18ba)) (q (ReplayFast.packedGroup 6 0xe64675840501f233640d5829900fe013c31c86a90c6e3b7c6a18ce10a3a03ac77b8ee7043a34ec00981db19ca0e3c66f8061135d195600f8023006219526a1c01f004600c46a180cd019633bc67282a71ee1350e6a180f919b2353415682b319c6339c17683329a9b353467a807f01f233640d58299030a350c1cc8ceb01d600a4018822d044e0ba417081dd1e2e040c677846508ce113c678840b09c2135a6a6c07f01f233640d58299009e06146a180a51d224a941cc8ceb01d600a415a822d05d20b8420c838d0c260c126a1c39919d603e466c801f004600a401883f9080a0ff467a8cef056a4af47b8822d018603840e28c5c9a5303e466c81ab00fe0a640758ef70c82053c6b9433381f2336403f81ab0532013c1994ca5881233ba64bc2a9055e339467180cb047634ba64ac24319e51d6e673905d19c51a4e07c8cd9003e008c0188fc701ce339c7ad82f119c1198e2cf85a51f5a33d21ccc41507311936065933319e5192e11d8557000a085213ac2430eb63b9a0d6c22d073e0ba42328fde8267193434b8fe481f304cc13a8cf50556339415a8ce104720adc67382b119c63f24099827519ea03e466d82b719ce0ac46718327035a03ac324c6490cb109d63318659026609d467282a719c20aa467382a519c6192c67582eb0df9198e07c8cdb026609d467282a919ce0a946718327035a03ac324c649030d09d613a8ceb0c9704cc060839884eb03ac07c8cdb026609d467082b319ce0ab46718327035a032c03f82990cc631740268405014a192c0c34663826609d467082b3001a474213ac133015a006413a822f0476198a30cc0cb0a3a431466f8cb3194e33ba13ec0351c8509d6015827507fe10146778c9519d509d606581ad04ea339c0d680f919b601fc09980c100563ea4675851d21e509d6065827d19e506b609980c1015a03e466d80fd0532007c0118099014206940d68cdd19ce3a0c0069073056633d462e8ce519c208ec13a8ceb223234b41d883a71bae33bc6788ce9249211d40b683e90966356a13ac0310d2633ca099c02b026609d47d48cea84eb325c67a8d290046007c01881330186031413a8ce70c32338407c8cdb053214742028d4319ba06946524d43818a003482f8cbf9b0a446462e4c979a52008c00f80310266030c13a8ce70c32338407e80fb005635346c58dc319da325c65f85d10ad20d1467182e902723d8c32c86af1a85325e0188275192e339a6e1c567192e17426c5cd4d026609d49358ce6994b01fc77392fd05d232926abc2e90689353613a861319cd350e2ad83cf23660d5c6754d29804604cc30c8ce1197b19c46794c978c1e0bf41a241338c3233843608133087710546754133881633bc30c8ce10e3e04cc671843b0ddb106467a443b83be006484a851d0cc21aa421d8357082233b2360cd3b19ca08fc64b8c5c82670fe430c8ce101f2336c14c86c1034a337420c84150816003467a8ceb19de317428e8d8502651b061fc861919c2014407c8cdb00fe0a6431b86c1083233d465e840f080e33ac67786ed0ab63fcc67946ed805209ea21dc3f9015e0e3c37683a918ba10ec7764cbd81f2336c30c8ce1005209ec67683f900fe0a6402886390d66156c20a8ceb0d470d5c1e742758d46106413a4671806208f41218ce51bb2317213ac023003e00c406186710c961a8c36f80f919b606b430c8ce101fa03ec075802b005232fc65e8ced04ea350a65ec02b0d4632f467586df01f2336c03f8299035a1864670805101f603f4011801f0062030c65f86390d6619c432580eb00520d5c6948d4384f638646714d298ab60f3a13ac0510ab615ac13a8ce2997f00c465e8ceb07fa33bc65f840119d932fe65f842f086247b468185850ba2120426e4cbd88fe46ca338c6a30dbe03e466d81ad0c323384028807f0532029433883fd07f633ac65e8cec8ce300ac07d80fd0d4603e466d81ad00fe0a6430c8ce100a21b7c0528023003e00c41fc80c30ce233bc7b880e119ca317411d82c50b3e3f4c675840119da32fe2cb859b0ace18342e846df803e008c01880c5019a030c2068cee8d47007c01180310caa33d407c8cdb035a1864670805100fe0a6436f86371e1e3b7c7868cbf08ca11fc675851d072a004c3514cbf8c32338402880f919b601fc14c81ad0dbe18dc76f802b073633ac28e82eb21e6440c69d823f19be33944d7ce7318b91b7e07d80f9080a100c6758ced1d4a0e5a199c6370d2e0cca30cc01f004600c430c8655818a033436f80c28c3332fc675805301f2336c4d782f919ce06b407d80fd05fe1744174807f0532186467a865519de0ff431b869700520ccc6718569266d195607c8cdb135e0ba417c8ce7197e33ac30c8cf5003e008c01892bd081a030c073930e8c33014c0d6807f053200a420286370d2e0ccc32a41dd880a08bc0ee8c5d075a186428b8cf2997f26bc09c802b07351c7e06686df881633ba14ec67319510a66014828f05320a74116456d801a0974070806f19ba3394677814f0b4e0eac447438d8062048c095846508ce137467884e30c8d0a8e677905f01ce038466e8ce518ba05341d99332853b0b84174829d19ea32fc67586df0ab60a64051809f01360a3c0758029044e08bc1518ce505220a546718ce70ad215ac17c82fb0ba233b466c810106ae336c1c68c5d001a) (ReplayFast.packedGroup 6 0xa6400f8023001a44dc6c28c5d19ca3e7c09386a70d523b7c316864b023a01aa093c39919d636140388cf5014a003462e80f919b20a6402781c700e6195430c8f9f25b632dc67640a580e233d40328ce1003e008c11780a519ba003489b8c5d04763392052c07300e233d430c8655038e0e6467580f919b20a640758019034e3fec052863280e301cc32a81c70266336c1cc8ceb01f2336414c80eb0032007c0118031024e33947bd8cef025608bc0ed8cdd034e3fec62e8dd901be10440388ced028e020c31941db80e6049c67281c701f233640328ce10caa0a641cc8ceb0a3a38446dd412b80e6007c0998cdb024e33947bd8cef073233ac0328ce10a3a19540e380f919b20a640c381a719ba003465f4127873233ac0328ce10a3a01cc32a81c701f2336414c801f004634ec0c381a719ba00348008c5d1a5a33ba039c1c700ca33841cc8ceb01f2336414c812700e6076c67a851d1c22339c15482af19ca338c69d8cb30cae33bc33086a920f232446768e6319d101ce06081c700ca33841cc8ceb01f233640758099019a032c6778ce50d260aac152812b19ea338c322851d00e5076e0e3806519c203e466c829901d60adc1588ce719c606bc1788f6a824f071c0328ce10266336c07c8cd9053203ac2588ced0106049c0ed8cf5056e339c0d78f5083b7049c0998cdb096233b40e3806519c20e6467580f919b20a6428e8e111ebe339c2ae82af19c5049e06081c701f233640758099019a032c6778ce50d260aac152812b19ea338c31f86af024d071e0328ce1073233ac07c8cd9006211942338cf1038e0334065865519de339406084e10d260aac15284d719ea338c28e8db7217a049a0e3c39919d603e466c846719e211940328ce10532007c01181c7034e06bc66e8ce7001a18c462e8cf503b640046778d85047e44620edc0c1067a41ea0e3c0f919b2019467082ef03ba339c1cc8ceb01f233642338cf108ca0a6407581c703b633d430c86310c8e3bda0eec39919d603e466c806519c20bc40e381db19ea186420c841f053201946708023197a3b9a0edc1c700ca33840998cdb073233ac07c8cd9009e0a64075801f0a3a07747878ef71dce3c3478d81471a760874672801303b63dec1c78cdf19de0eb47518c5c83bb0e64675806503ba33820e3c06519c20e6467581c70102338c1588cf503bb147403e41c7838e3394056806519c203e466c804f053203ac00c8f0f1dee3c6c0a381dd19ea0ac46718f63045e08ec0388c5c83bb0e6467582990a3a34ec10d41c780ca33841cc8ceb01f23364027829905560a9467a8ce30a3a020476c8db6814b051c03b8c5c80cb01941568ce3056a33d40408299054e339406580f919b2013c1598ce7035e18e435981270d86193c31b8697018203ac01880a519ba0e540d7846509be18140e381210669049e0998cdb073233ac2588126814b01941568ce301020a641538ce5019603e466c804f0566339c0d786390d660ad467a813319b60e6467580a508ca119c67884e3083a049e3838cec814b003462e8065054e339406580f919b20acc67381af055a338c04080ad053203ac31981471f060552032c13319b603e466c829901d6007c01180290062195403280a519ea186420c822d01860ba478b81a7035e33746738613024e075426e40a580ca0a8c32a839919d603e466c855518ba3fec0528cdc823f054c03540a58aaa31741cc8ceb003e008c0148227045e32bc2df81fd20dd019615186550266336c1cc8ceb01f2336414c802908ca119c6788065023e029467a855518ba053466e84e3083a33b404181dd044d029607c8cd900ca047c09086550266336c07f839919d6013c14c80eb0052186420c822d014a3a441c686130bde0c12032c2a30caa03e466c829901d600a40328c5d001a33740d3855519ea18643174555873233ac0148cf30aaa1ad4672406581f233641518655053203ac01480650c5e069c0d78cb48c631064309907a883b10449b94065873233ac1d6800100ca18b435e841c8c5f3bdc174822c854719540998cdb073233ac07c8cd9009e0a6400f8023006233bc800840b19ba030c0d380e118ba0534317846508ce33c427084d7096233b404186c30c4a0a8c679462f8266336c1cc8ceb01f2336414c80eb0c6618bc04183a719da33a42588e628c3300a404080830d5a338a1cac14f0c650cce2b59336830f403c97d83948267061c67380230c623394099801f00620ccc061861919ea350c67080f9073233ac66c86130c920ff4683905f18ba33746ab86ee8c93186467a818719ce184c09980311aae18c467280cb1a51061e3188ce51a86338407c8cd905e2061a318c61919ea350c67080f919b206ac14c802300620aac36f83331bb2197c62e43338c321bb20c3c1330196186467a8d4319c203e466c81ab00fe0e64675804f053200a40c3863106661abc671827b0ab615ac3518cec830f0e6467580f919b2007c011803107f20ff40618cef01c2417c62e861b19b904ce30c8cf51a86338407c8cd9035603ac15b82b119ce338c1938133030d18666a18ce101f233640d5807f073233ac14c851d080a35343248ce5019618644d78c5d05e2325c67346499a9a0e646758d4319c203e466c81ab01d60a941548ce319ce0c9c17886490df9353632a80f919b2350c67082ef135f))) (q (q (ReplayFast.packedGroup 6 0x250a067c05119d633cc35a8ce501be168403e8e730bf6337c126820880a31054679805104a60144679807b0062037c7ad812519c10146679807b0062014467080cf19ca037c7ad40cf80fa0144670836d001a33740698ce70352033c67783ff01f1033e03e80e1019e01e207cccf30b460aec2bc807d19de16d43aa87531da9034e67985a3057615e403e807b001a33741598f6f044a33bc2da8e0f0aa60ffc3aa8ed480a333cc03d8219001a33740188051014206a40d28ce719b6324c2c1405199e601ec10c80d319ca032c2d181b100a233cc03d8055009e19bc3358f1b201a085c84b8ced03b2337c1b0803d005d034e679807b00aa00c406f8efb1bb2338c1548ce705d6195c32c86af01be01f402780310cb6336c0c884b119da100c69a870a80fb034c672803119e601ec03e82c91bb101f638f80d319ca09746708cf300f600c407c8dd900fa0a84376407d99e601ec01880d319ca03e46ec86ed19e601ec01880d319ca03e46ec83f904ba3384028825f19be08bc0068cdd0a32425c78d807d1e1e102c343841519de09c4678407d99e6338428c807c81f3034c672825d19c208bc679800d19ba0a3c15582a9054a33d46738ce30a3206a469783ff1c6a055467740d3846e034c67780e1019608bc679807b001a337402a804f006233ac07c812919ea103406182b505620adc6708ce319ce02040ef81a9213a100467690e50cda336a094cceb01a633bc1178cf30b4604a41048f77019f051c067412981a633bc12d8ca719c103e60708cf300f60154018851b0a2e338467a82b51e41034e11b8ceb02c2338407c8cd904b6337c679807b00aa1ad40698cf519ce3a0c63d856c81f3003466e816119c233cc2d3822f009e00c40b7813d05f2339c38680f90cea33ac35e83fd025105be0b08ce104b6337c67985a7019608bc0a3816f19e20f042fb823719d61e9c35c86bb0d061b6c33983250ab207ec16341c59daa33d20b0ccf30b4e08bc02780310526058466c81ad19d606c433a86bd213633c41e08dab08fe051417a813e8363032c16241ad85260ff41d5851b1b561ae47868f1b1f71058614980cb045e33cc0068cdd034e08dc67583fd07564cf20aac0cf02c233c2066cceb19661bb205dc4150176342c0bd40bba03e33c41e1841500b201340188ce501760e7c23f847919b2055432686250c4e18f406681ad19b6021c061812b19e5033606682b3055a0ad46738ce319ea06bc04086428177407c67883c3019a00b41a8836119da0fec05d822f2102491c6718cf50b4a1ada05dc35919d200d41b08ced203e33c41e18415019a019c3f485a519ea0ad405d417b806201747ad41518c4a18f477780a4826714bc679405d81c633740ae85bf19be038c02e804f0266393c67187e51fd63362099ccf301ce33bc0718cdd1c1e0ba42df8cdf009a03140278031049e0f1403586290c4e1a140998cd905f2339c78e8dc719e2190c79e8cf50d2a105c3898cf8826703140738cef078a16fc66f824f00d6038c66e87e519c619440f48eb119cd04ae6728255025618a4342805d015a058c5a082e91e3904ae062812b19be16fc6728163266504ae01980c507e2019c66e824701c63392093c04f006211942338cd905f2051208dc23b0526032c02780310c4e3c6c035864b028e0554174813c820333a401a83c30476198c3f48cc8819333640d78cb8817718b435e86250d360fec26c8ce9006a1fa41aa8f4d079e167c05d8cf4814713cc289409d9976317204dc05700ba032c67280cd19de00c403d80691ee1026603d80cb19ca0334677803100ba01a437d8ceb0766027404d8cd91cc23dc402c825719c2146c17783af043501a662e80c919ba032c67280cd19de0274062804f0062030415582a7054a33d46708ce30a32090c32b86610d5201a467583b3014641dc1d7835706a611940a38ced19d204fc1f4815509ce10d2034cc5d019633941538ce104860aac67a8519054a338c32b8eeb0c4a032466e80cd19de026407c814702da33c41e38069006a1f4a07cc04f006203ae23f813e813333640658ce5054e338412182ab19ea14641528ce30cae3bac312865d1d220aa467380cd19de02640a981b11fda11940018069077e43d467440a5a04a336a051c3b320ad01c601880590c5619cc03d80c31eb60ad46728cf501960954654406598ba027405080a300e2342c018806500e70aac7b8407180b2378a032ccdd18ba339403283f90062030c0388ce100e6071462e814d0db101ce66e8c5d00e233841fc803100ca046c309807309ba380c05290ed19da1004675847108f208b4678817b0ffa046463640a580620fe430984dd08ca01940a6809d009e416c37883451d220bcc17d862904a21b72039c03120263eb2038c09d0142028c32f4065856a0adc670861b19cd013e0188023003e00ac07c8cd9073233ac0998cdb01fe040402783f9080a10041fe8cf519da33bc25883e707c2159c2e8860d1cd243b466e84e1232233c415a82ab056e05446708ce519ce033c30d8c5c809f04cc66d80f919b20a64075801f004600c40e3807300e233d430c84190186013c677905f1ef6038466e8ce518ba0534871404f80e601c467a86190caa071c07c8cd9053203ac0278cdd034e0e52027c0a500e601c467a86190caa071c0328ce1073233ac07c8cd9009e) (ReplayFast.packedGroup 6 0x33ac0d780ce801701f4677809d000e33ac02d801100ce3384149800d18ba08ec065803101d6338c08d8ce9006a0ee40698e1b0c4a020c0058eeb19da0854207905d05d6339a08dc00719d60d640038ceb1d26001c21d40eb80fa33bc04e800719d600440338ce10526003462e823b019601340408f0f0c4e034c67483591fa60712069c0350772153a03ec09d000e33ac02d801100ce3384149800d18ba032c0268031081201f4679807b01860ac4671808101a63c3c3138fff0fa5034e03e800719d6016c204803119e601ec06182b7023501f60038ceb0812016c0068c5d0022019c670823b019600c403e811b20ba338c7378ce9006a03ac35886271e36018c0698f6281d7001c67584091d260d440758ced19ea00c402d807d02364174671855d013a0f3a03ec0eb19da020c0038ceb0812027402d801100ce3384149800d18ba08ec0658031023a34bc03e875a823b00440338ce10526032c0758ced0106003462e804d013a18e43598cf5201a19ac0038ceb081208ec749835102c101f604e801100ce3384149800d18ba08ec065804d009e00c47788ee7000a0ba41788ed300fa336208dcce7035e3ebc66c40eb800e03363b28cea819300340b18c5c813b001c675809d19ea100c664409d8022019c67082930196003462e823b013a03340648ce7000e33ac02d8d0c819b38d467a800719d611c4835409d800e33ac027803101d6001c675804f00621a5423f8144800f013c01880cd014202740038465027e1a540a240d385d2013c0188147023a37aa066c06719c2107c0068c5d002208ec14980cb01330264679407182da04fa003c09d00ae01c4200800719d901c6008806719c20a4c0068c5d0476032c20f8186800f01c4677840b001a31740188f01000e0e9c6eb8cfd0869001e008806719c20a4c0068c5d0476032c88c8cf519e60ac428d8ce30cae198477586a90c4a0e440038556813b00440338ce1001a0272038c3890022019c6708293001a317411d80cb006234b406683ad07fa33d40388ce301120ac4061805719b2034c38e804d0d863c3c70d8f9f0c4a3c6c002806b02420852069c1af0252339a038c06719c2003462e801107fa0eb46968cf507120334027807119ce0adc069812919b23f3c043808b19b633b40d2835719ba184c6b0926b0236156c35883ce82530adc01881ab19b6021c86d80c281a7019c67081df01020ff40068c5d075a0044149823b0196013402780310d863c3c7cf86251e3611940358215028e0484069407180ce33840ef808107fa003462e83ad00220a4c11d80cb009a013c01880710d863c3c7cf86251e3611940358215028e0bc4069c13f19b101c61fe800d18ba0eb4008806719c20a4c11d80cb009e00c40d78cd900e208543308eeb0c4a155c0358007028e04fc2328fe080e3019c1758ce080cf004409482b519ea034c6778067196633aa033c1290022034c67782ad19c60a3c065800d18ba33cc1e2806719be1d9403840678066091c14082bf00cd034e09482ad19c60ad467a80110196003462e8cf304aa168c0aa8cdf04e6034c2ad855d0cde33b43138d2b1ffe33a20aac011025233cc038800d18ba095415a8cf501961d946758ca9076619cc655407183c200440068c5d02520ab467182b519ea03040598059009e33b42ae80711ffe33a4025802f06b20d7c67585770766145c5ac41298022003462e812919d609440aa4129825233bc02c80310812342c0614155801a317464d815482c30a5c162857b079d05560948cef00b233cc00880cb001a3174018807b0186103467a829d195504a602c8011006233cc03d80c3082a33ac35a86ec81a70a44069401199ca00446794125875a153a034c3b90fd20d542a7857b0c4a1a6c1e740519be63372008c00d18ba00c403d805100220494670805902f616fc66f812919d6145c67a807300d104a60068c5d01763292092c05100f600c428c851b19ea33ac1558f1280a301440068c5d00b633ac1d987b080a3003462e825700a1026e7d38cf080fb051c09e405180f6003462e803100a233840bd82a70b7e337c03e809b19d61bec05d8cee81f307ac113409b801a31740198d5519da101c034c36f19dd01460288cf500f6003462e80310542026c77d80c319c601a432b8eeb0c4a03e46758405013103e60068c5d1cca003462e827d00cd026e150800d18ba0fe403e843b01330ecc30b407d801a317404d809880a301ec03e4011801a3174121824f19c216fc66f400d846e33ac679807b0022338400680ad015e037c070867119ca06b4677400d99e600440288cf500f6015401880f9001a3a14672400d99c208dc0288cf519e601ec02a8031001a030c20680cd19dd0036679823d046e33ac28d805119ea003466e82b1056e338c67386571d321c3207cccf300a233d403d800d00aa00c407c8ce50b4e33bc20680c3056e0d3a07cc05119ea33cc03d805500fb00c4742401180a233d403e800d19ba0ad49799081248e00447078ce30036337c03a8081046e33ac0298cf3018a037c0708ce519de0a44140824907fa3c42067c47f19b1014667980510a2e33ac28c8ce100fa033c05681ff044d033e679807d00a2145c6758519019e3382069c2810585033e03a90550e5101460678cef19e60144675807d0c4633a41d2807d01c233cc7de8cdf049a)) (q (ReplayFast.packedGroup 6 0x353a001c009001633640068c5d000633740a68001000e0314027801119ca0a540028ce719d633cc1d9815126650046007801119c1003e000804f053e339c052800b19b2000400380a90ca633bc004800d18ba000c66e814d018a3eac7488629037201aa004c00d1d11000e0008007001a31740718ce5052633840018001000e038c672829519ce0a44671829719ea0a4c670809f001a31740028ceb001218946f48465024e18c46784009800e417c0068c5d01c633940028ceb075a002c66c80c5023d0016000829519ce0a44671829319c2027c0058cd9000e031405780a7001a31740278e4f05e60bec8fe815308ca1b746f486248003002c66c8007018a003462e800101420014007905e800b00040068013000e03a40028ced00120332002c00b19b2003420180048007000c6584013800202840058cd9000e03140068c5d01ce33bc007cde3001233ac00680bb18b900260058cd9000e00341fe840519de417c002c06519e9000e00380ad03c208bc1134001801a31740008ce1000608bc128824b19ca337c0f085508007002c66c800d18ba054c001800b19b206ac66d8009009e4092001c00900023384002800b19b2001c062800d18ba0134769800300663bdc66f82e900f90016027807f014900060068c5d001633640a980090002004c31240018d82001c062800d18ba018c00780010009004e31e800b19b2013c7d580a4801f001c0058cd9034e337482f80c5001a3174850806b19d236141e1809b19d500160078ce50d82002c66c8007018a02bc0068c5d009a1b0c7878ed3219a189478d800508ca01ac10b838b0d39003e0058cd9000e03140068c5d01c633740d3865e8013002c66c8007018a003462e8ce7035e003c67280e319ba05340048ce1192a3452004c00b19b2003462e8007001e33940718cdd029a017467380c50df2337c01980130e1e018c0048e2c8027003462e86f90845003e02e800d18ba003c123823b00a2337c0f08ce0801f001c062800d18ba01340058cd919ce06bc0348f0f1e363bf4361862500ba02bc0188ce9006a33841788d150c9601c4009805f001e04946c88ceb08ca3e6201ac05d001a317401a803319be01f60f08007015a08b201ac00b19b2339c0d7800d18ba013400380c500d23c12018c00d18ba00d4018406980ba339c0058cd9000e02a40068c5d009e020404180010012338c676806919be078c7b68ce900a200c4312863d02a63fb2038c2f10429014600380ad001a3174117823b044a3382018c007018a003462e804f0062034c031905f00a101a6673800d18ba002c66c8153001a3174004800b19b206bc00380c505da01a202ec05d19cd01a60918ee5263d017602e807f19b6013c018818a8027002c66c8007001a3174027803120be004a02ec00b19b206bc0068c5d05d201743208ce480cf07843f1405d800e03140068c5d009a002c66c81af1e1e3bf4174804f0062038c009ccdd1e9236f2005c007001a317400980e319ba057402e8ce1001a317411f805d19c2019c775806905d23d8c671800b0be2001c00980e319ba039c67780ad001a3174943932303b211bc10a8cf1013e3bd202ec00d18ba001c02e801280d3004c003800d18ba01a4018804f027a001c00980e30016003403880670d3e001c00980e719de002c232800d18ba0eb41fe841f072501c60c1847719d5019e003800d18ba004c033806980ba3382033c625001a317411f80070026038c66e80e719de002c062800d18ba019c678847719d60eb40ae806a80cf0f0c0af806a8027002c0678ce500ce3384149800d18ba08ec005846500d2189434f8eeb00e2107c10b8013072101c6005800d18ba0ec423a8cf080d3003462e8ce500ce338411d800b000e031423a8cf107620324035406780d233ac0068c5d009e019c0038cf3076604ac35240698062013c033813d05ee002c2f88007015e3f8c7494067801604d40058007015a11ec24081eb0459002e00380c50152029c0068c5d009e00c40a2813f05d2051c34a800b19d6019c672806919c20be417f82f719ce0a5412886dd0c5218ac342867306460b140388cdf03c21f8c67481331ff901c60a3800d05823172034c00b19d6107c0338ce50526003462e823b001633ac0278031028a04fc34a8007018a0262033c00b19d6013c0188145027e1a540a382e9000e03140068c5d01ce33bc1d6806719ce0be4670823f00d61894775841f2005019e0058ceb009e00c40a2813f0d2a0ba40088ce1083e001c062800d18ba0a7c0718cdd0352039c67783ad04ea33ca008c007001a017462e400b809e00c409f8147000e02bc0068c5d001601c47cc92b501d20f346df400b809e00c409f8007001a002c82f81828017013c018813f000e0034008800b19c90046006841b009e00c409f80070576073c074400b81c6060a003c00719d610540038ceb001a31740338ce10016004466c81af19ce00c402d905d19c603ac3128eeb0c750046065807d19de02740038ceb00b600440338ce10526003462e823b009e00c40a282e901d618947758f63042a086c671800501120e5c7cc80c319da33a4158806919e903ae065807d19de001c675800d18ba00440338ce10476034c34c40cb8196339c03e8cef000e33ac0068c5d0022019c670847119e2136408040cf88fe33aa065c00b000e) (ReplayFast.packedGroup 6 0x25f429589808127024c66987971c81103e0e38e2e881315bc2ba82b12645024e5b18093199d05de1bb90d881bb03740bb85fb08c5101691c8457049d100e27b81e10a1d05ae0b592b71fdd0e1e1c3855e87ff27348d0419587fe32720c9c193033206546ac41938002064c68b440186222a721ffcc8b033a064c67f4367895a10441b343fb9ca211821fcd10125550fc6151845e87db1744227844d005d0f9630a84de879f03dc68c43cd836e13a21e4c4f303710ece22b8e808763346437f8512875f17ac3b043a9891a121c45f43a7886216da1d1c31d14e90e660449116872b13e427d82a28727454480a91d685df0bbc6c94391800235b41418d70871f219c55a848b15850e360638000871321144ce436fa26e18520edc0e70871071e0ed81c686db10ac2dc83f301b20d8a02fc05f075207120c6c18d21ee11721b1c3f321d20fba1b0c09907c90d7e95c85cb206d0826295838b0bc61b1436686d10d5608248bc83c886af0d642688e9286ab10fc6d88493051e0a8c1ac845a86a703747de4351837a063a19ac62325dd0c9609c810285ff49a485f42b380d20acc12542f18166492c17842f59d521bfa178c5f11dba201a041c08311510b2e459810714890b1e18e88d680ff01fc47842c5858a37442d18de4858b169c2d08dd285873e3c849930707ed0b0628980a306d10afe21585b8855b4c349c142a99c9e08b415a92d4854b17242e792c68547042c086802e8013039400441c58a4e0712150c1c31b810a7e2ef860681270eac049429d87ae4e1214cc1d326310a5e2008c6e852b05d474a4291810a3d72147c49326a10a06302922684e317d4138427d887e4d3213ac055258109ce170925c84e31754606425b836248ba12bc311245909562a0916484a70d641b1846084a30e5c87a83f2849f011c75d4049821e044c02487be849b07241a74045808a0d6c1f683828497171c885406380c631d41d883a90746330a031c06304960ef41da8cca849738c41e18cc080c7018c71941018b8a17340804249856608aa123c2270b7e090e27b850e8463061425941fd887a11ac034406b836e01aa0f4ca6b046207f454285e903d22942118c1fd150a17fc52041e988ca286c0fe8a8503d22a0c2f38a870b2629ec80b857f0a6208961c58e44843b15fc1188be884334c5c7e0845c83fb07f442d821d03d2473c1128a8703d2086454141fd9482074c0fe42199cae15fc53d41fd893a07f40c081c109d2086452f41fd83fa043424e81e90486091c03784e9086e187487b916907ea115c2598a5e848f39ac2744243893a102c27441fd844a2a1c0f48a832116294453d91cf0afe07f472b42418446165a11ec099070506ee0dd818e80131034004423b808a3e2211bc34d0b6d08762468a1a8437110c04c921084331efc3fe84411a564c920f4c1e9085628ba0f4c21903d212ec52f4219896e297a0f4c1e90b6e1e1c3c48eb283d308645428579043a12141128a871cae16e40f4821a844b12e452f421d89d21e243c381ae84370b4448a42198c06126c520421781b20f42104c4ed0a56147a0ffc4191e7d07f62438a1a80c7018c71f41e98a9a286a0f1c5cf05be062c94e41df870a01141f941dd8a0a19ec0d341db83b6314c2c08c5683b715f42bf8c50838f315462d857b18b103ee07d82e2838b13b45f48ecb219d06e62ba856f0562166a02fc57f00bd06c60d88487246106c6442848b165506be9b585b882bf11640af41ad89ce3d3a0aac15518ca33ea0d5d0091a3106a602484591d5204520d3c2db05cd06961828307056603e20c8c2b30459061e0fd86c70cee467c28240eb8022172c81a40e381c603aa0bdc44107b64d6c230416f87b64d6a007c4f30022028c3cf81e30086003a0b5c4d3204505862f186bf0da211a20afc04922b60e120aac08d18ca36241438d8e82a300a401691eb20520e120a6c8af020e28fa06bc0d7012904f62be920682671614889412b82d60c02094c40707c1049e13791d6806f00dc1804125839e3b12091c223066e490208fc4870716461c760411d8ac21a3c194411b8a1a3f3427a915e82033f8c1cd40e38482136a002c0052196038c2a08535188d038e86580e3189903ae26d823f04663282071c4ff2196486a069c02d04f209fc15890ea819f0f6c7e540cd89f60042065c1752245032601e8076818b481428240bb8b0a1852052c2cb26dd02862c48fc2813f0de4230409d808e00f40bf409b813617542eb8c24813717642eb8c17097e2fe204cc02b003a043a041c10714710206045841120d9001e0038d271a3a0a04690407f820e2a2203ec07d1a7e056c640407d8296054c63b407186362172035ce9709b901a62e385cf0609019603288f280cf0e2c2924065863a2a2a031cc750772333202fc52709da1d9a02ec4c326d2030a028c05900cd013e9978c68809b11042ea87fd08c212141b59380806b0b6c0fd936704de44540cc82e6806710fc95c40318b8213ac1bb903708c207cc8c7401384de4d22008c3db0ae9003e04880ad01b63aac13d400d87de3d1c1fa400b8b9a17141814009856e41c2003c0071c2e0a146fb4007850e0a0c6f8400596aa418c87f8b648007164c2cd84130ae9000600182e9001e33840058cd90002001c00286f919be180467182cf2605001600182e9001e33840008ce50522))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d435b831f00aa208a35bd37110ad1ad622085d08d6700ec23046b182620c02063c001018e354a356c487091a207228bc5170b610dc6356845d08b60dc415146ad888612c4151837908c51aae21880c2842f085c15f46a983960602351c27d0d451a9e9a5845c8d4b01ec21581af20611a8e1c18fd6849f093c230468388821a0a350c1c301851a7e2fa80048d3b0c7445f469b8832444a34cc33b22260d3c34a86168d2f0cdc16487ce8d2b0b3c1a74693863a22b2347c2e125511a1e539831d11b11a1645d831d14991a0e83a8f9687470e8c46e427384e649c21fcc55907f1197632e8a9e8cbf19545508b4f1672197c5a346558caa0c4450a865506220c5c341884b0cde284a341c311141d195654d8a970caa19bc54c467b891e3f5a33ac1d32061197e337865e8ce709bc37346718662395475c466f8882074c24e818d09d212cc8ca83db22d119b6137813c8abf15f42af436186c247b2335c3470bed198e0f7827e8cc30b5475b405d893a017232fc891061e287a118c3cb046119761888a1888f31334267846789b616d21b7c4a90ff90d9e1b58466822b14dc5a940b781760d9c08a405b88f2016c3ed80b7111212e444340b786de02dc1878a148cb309b4008436f88f2016c1b7811915350dbe24d84b91d7a2a6205bc4790c66016e02d80b7169e0c4450a40b780b6196425c80b680b711e4302865d0676444c20c865f169e28543d68b450636133c49f831d00b60dbc1a78657859e0b24061436fa226106419d85ef039e0dbc32b80c28cbf197426284b9168e284c3d5831d110e12740e9807309d1197654d84b9153101ce19d911300e60d3a32cc4b9168d195e19d834f22260ad47ee83008cab278c18e88628ca74ce430a46518d8a1b84903401f803e0c02327c26f2021193604f85588c97054c0a58c788c931344061464786960dba322c30f123d190e19d85990b45190659e86148c7f33540a98da88c7b07cc0034405880a222a31dca1f1096122c508463996ae222c2458b3e8c6f122c58e4633893639da318c2671f8a098a317d0e704c118b61338263007e3f12315c26b044208322a1c5430a52250a0b5c4d102d518a626184da880b0c7450b4015802a10121fdc01507f50e6600a839887db00541f643f9802a0fe21f8c01507e10e5600a839486ab00541aa424f802a093a1b7c01506dd0a8e00a82a285e3005417841e3802a078a004c015001106be00a81ae8c4f00548bd4081802a02020a8c01502a1017600a805c81430054050416b802a05aa312c0151e01186e00a87e28c3300547b64073802a01ca30bc0151d09180600a88068bef005464645c9802a409a088c0150221170600a93648b6b00549a945a7802a3ad22d2c015264d168e00a92b68b43005495e4583802a408a2bbc0151a3d15b600a92728abb0054949455b802a46422acc0152495155e00a90288aab005488d4553802a41722a8c0152015153e00a90128a4b0054800451b802a3a0a28bc0151f8d136e00a8eb289b3005474340c3802a030a017c015005d12c600a8e50895b1b8c36940cf8b0a0f6c0678c7103e2171415780ba890344148ce809488f311e4597447ba3ca285223cc4b9165911c62388477863a0c444314471a42a278a237c363012200747454465a03a157a1b3c2af03e20d9c78141159f9604548ee445fa5a616c4227c0151f8e423221dc029240110e69148a0c85db0ddc007424b86fa3414230423387b63eb42b941df802a3e2a08ac4f925d102de1888a128153077c755405b911212e4449405986e2116a02ac97d063a2442010c0f1027d007e702813e802b08cc00a801f00aa008424a90b723dd015639987930ef5007e01085eb0871005600a823300420bb4125401588ca08cc010801f002a02dc08a87a50eee10e42f590a70152016c02c80550efd016e119805b216a1cf485487410a6235da21cc5fd0041108e2788e068497180c0104057990a05746c34021802a007c119810f08de108c119805b00b2015c01087250fe61a8412585f1087212142414021802a007c119810f063a08cc010805900ae10ec85a844f0ee1108e0108015003e08cc087880b08e2005400f8233021e016402b84770d42092c21c848508ba108a21cc05900ae10e4180832f00420b44119845e88ef1fcc3924471802a007c119810f08df1e2c11987430042016402b90b506960c04967446b82a6053c64c444f86960c0221cc44f046710e411987388043008423791d90eae10e43a4805700aa11ac0bc83110e9a0d24704446b82e611aa119d0d1046511be02c805504d2113e010844e88d7015c02a817921a21ce2227c44f0ead10e621c873888cf1b24284444f8e920c74390443b862e0c44392423380ae01540e98178804310ec117878b00420c34119844f0f3910ee18f84670876074c02b8055087243440bc443b887611a618d8a3a88771ce421d846786361c9222fc7430e821d1c8a6873c889f0d1c7044021802a00841024233846608fc851444d84de4572054c0a900b2180c16884a1243910ee24e843980ae01540e9818088471cbc24587c4883f13b41c585030fe2433a176c49b216e02da119c055214608cc11c8c9e85d70bb41758d8c85df0bbc705441d8af616a220bc6c50d9e1a24334867d0069105620a8417189215145ae44178a7214b45ab4415928e) (ReplayFast.packedGroup 6 0x30a343d0450d0e0adc19c86aa8397072c0bc448389061ca239ec54d0a6a253a394cb1b0a6a2dba352c43108523f3a241c255007a17d4241917d0d4a0afc377836d094e0aac80d858707b6091c739873d03561ca239ec13109bd1ca6180834b02f1120e241813502a3054418f831d2485120e12a803d0906406c2f891f90e39120e24184bd1e7d120e2f8842b09c2120a390c4c101851c4e27992448e1f4204923857084eb09d439c46b189ee089c005467986721ac2201c31b15010c1e03d8557025a172213ac403060504de09683071e6a48e40bf409d826e05da01ec255007a09d404e4483a07e0bfc241850d06b205a222bc5f1255909d61689045209216e4926840d1e9e038434a924f04d213cc7e687a11a4a0bcc17d86b5211d05a62868fbf0a1d059622985d0826f03c408780470d81027612a803d013a054409b816908ae09d42e5816501e211720b2c25509ee17142e685cb00f61b0430d816484eb1434287837d23f2402408787fd0fda04fc05f8275211e494a22bc0c9009e3a5c7a7867884eb02fc8fa8f3e82d300f45b54137813a17d425584a90be2095423a813682cb095494f807b049e1b0209bc71d23f204da04ec16502d2095401e871304ea02743fe84d482cb095401e81690e2604b413a86c10e42012c285813108ae05943874721a53e01ec28685cb09ee0fc213ac12d207e1ca437981ab23f209d47df850c84eb01ec2e284f704ea1c82394c5150a1e4a6c8b982f50b9a171401f87218e72060c0e7834b24991c4e2ab850d0a1e012c394830106920d1c36685b88aaf1734389416984aa027401e85f50946155c096813102da1b040b484530a161c3e7db807b069e0b5492484d882d317d412a809d0946155c0b490d88d8301ec28a850f06fa17222abc13723f21c742e2850d08b2012c394830106920d1c0bc86230b7104de28a850f08a617342e281a4813b1b042e681ae807b095409b803d013a1cbc2ab46fb80f61bea2abd2a123320b4482285b9081a10bc776936d0b3a079e27992e681930324849851482a3054429b854d1119054640b8535104904de12a803d03ce02743978721026e4024280413780f60954387837306f61564849921f0e5e143c2ab81510b8a04dc39c83370c021bac597473986061cce1139247059a16ca387c5150a1a13dc387800b0672402409f472f86ee1f3495c4721807a079c45c809d0e420952394c40304091c9628a850d0b9a171427b870f06151c8603d81130e3e0dcc1bd85590e3a17142879009040a100c1808337067218040c585b91df20d2c401471f8a2a14348fc87138b8a1c7237dc02f0b920fe61b9850c83cf027412a803d00f6079c95082d10b7210bc776936d0c020ce409d83f883cf02740f343f98be201ec17f850d06e60dec2ac86fb07f1079e12a803303ce04ec09c86df23f21c4c28587e717811c4e36f807b0a1a13dc2e4870f0086002c19b87128dbf01ec1a9c51506e6155a0f3c5f105fe1c740d7d1f90a1d027601e85f504aa01ec25584a9253e0ddc21f81770be2145428680471d42172409c81a50be20c140e1807b05e20c1c30082590b7100f62fa825503ce1c34251803d05a21b7c822403d80f6095401e837306f615640d7807b0a1e155c2e585c5013906be01e81af0c4639cc2dc41af8bea095401e837b00f60dcc0f3870d094606ac1a984af040a100c2ac81830e3e171c0d783e9084e12cc7c0471f86920c0a1a9c17f06a605f238ec307060a06d6201926c807b17d40f382550e1a128c03d85150a1a17342e2803d23d21724347812d04463cd40c0830502fe3c940da87138c020fda01ec2550a1a17142e685cb00f600f42e4809d825a069201ec1e704aa17d438684a30a2a00f4023850d09ee01ec04e818302621c3c0058337069618042dc470fa48e16fc2d9470d80f61c2e94f837702ee1434383c4f705451bf624980328df7100c18542ff89ea0bfa0f3c1e704a91b0693784031d85180621784270185079e0f3837b06e604d403d86c10ab218042138ec30b72100c168926c83cf04d428a850d1f9a079c2e6929524de0cdc1688ec920891b0603d8559026a40bc1788339018610bc36046f98c4e1bc621885b88ddf45f4215916b06d9117e03d858508bd1bb6052807b09a6134431380c3085e16e236dc54100b513f627e92448d3f01243fe42558d3e095436d833706721aac08a46dd95020c7447446ab85a201ec2dc9045081a1aaa36dc2550d3e0454343c07b05a216cc2dc834f0f9e103407281cd01860ad490e425584aa1b6c343853508091496292834e879f244c18e882484ab095434f83cf0dba0cdc19c811505a216e403d840d0012030c0708c7b04d20be41108179021a083236ec2550d3e1b7408a43cf84aa1a7c2fa811505a20f3c25186df8dba16e419b92e300f61034061812501c20be413446dd85a24b8c1a786dd26da0ad409543cf8d3e045416892e304aa17c409a81230b7201ec20685a10186038463d8179008e0f3c7cb46dd80f616e42d0834e8db714a42a08a19063a223236cc4110d751b46533831b12d9150e016827884ab1a7c2d982d1022b09542a18255022a25020f8c1f10ae51b360be8181007639aa21ac4351e9e039c1a746c9893a3caa361c1790bf61182360c07b0d7b136c2dc46bb88824d6a35cc4db0b651ade05591f680ab)) (q (ReplayFast.packedGroup 6 0x11be24b9031085612d40e8846f07a11e265078487146d1dfe57d848716051dee5dd8487166d1dde2438bfc807b00f459847678c4e16da3adc36b20a11d5e278811e842f085c26c4741866244ba39cc44124c51c9644b8487110519262be92f6872709bc1c9441589a6192208ac11508290d5e1ab921e843b177410e43b388560fda1aec35d07650fe627a83f8854f110c90841e385c2078a08fc535023d087629f821c848f0a9c123461fa3e2323a29bc5370c3d16969be85a48847178c211471f890e2ad236cc6bb0db20f8a38ec4a709d11c3659d8487177d1bb618a86ec89a33fbc26885a28df70c744f646f9865e4742376d16313e506fe88381bf03011b7e0e981828d83060c07881808d632d04134469989e236ba34bc97b1a02343c6d644718bae11c232ec3111501095612a8aa88b830b441358269254e16522d0c6230a2915365518311144514968fa85a088e317642ed8ac8880310042a68a0d0a9a100450c852908e2285a200c3110a9a10040048a94880310042a684718a4a0024386847088031704294854d001210022e0c65d0a9b14942a685c10a6a28b22e0c5350a8229cc00489f10e1a17022a6c5250d2e1a64188871f253e14d42a6800900f624b48cc84b1013a0c744384699862214d40048adc8cbb002432e46978a6a150400493768a4b149450785250622002454b45c1862e2162292c535147e14d400483111579120e573831114e5117e84580990d45113e2278311241d113e4f9831d10e90e060f48999140e004c54543079946430466083b719950bde1888a34849f093c1888317102109561888a28849f240418e881282d310fc25986b5099603ba0a8c31114b104de24e867481fb10c428d405d8622247a025caaf062228c201ec487176d002603d8255007a17bc004804b09e6117c7e6929f06fa15642e88483233212c2025c03d067600f402e80fd009617bc29240fd80ba012c01e8137070101760a8804b84aa012c004803d00f603f494f8203040212c42f787530ab2017207ec255001200f428782f70d810176151812d0ba20c14081850b068641440c7404b890601ec01e8009009606ec262805c8097095401e85ef0012012c80491f901fa05a42c586ed049d05962858164849f17bc38e813109ad03f635a850b049d012e00482550a2a0df4183850e801300f42f7825500f6012c00484f320363f348cc844f05c2174407e8776889f13cc3ad4009807a0cec227803d0bde002402581370a4b185432982ab015a088c90e444f807a012c00483818bde01ec19d83810ca60b441f6c5250b710e0605680bd03ae1a62004c03d00120cec01e804b026e17bc34b8652826f131403d81bb09861be4061400980961bb401e85ef04aa17d403d84a300120e0410181370d1e17243a983f9067619e422785ef1fb61a6c0f184d6826f09540258203007a01ec09b82f70b9104de0258255040600f42fa86ed094600242f7807b026e1d4c1fc850d0096088c01e85ef1fb60bcc329438184aa17d437684a30a1e13d41f6804b007a095403d851525360e0401f81830b8209aa1f6c255007a143c36f82f7825a1dfa004c5ef00f605a4358820305ee1724096868f252a16fc79a85b90012060217bc6b1040605a42c591990bde01ec28683ed026e1bec30d82f7246a1c9209bc2e1026d0fb6358820302d2162c8cc85ef00f60fb417086fb05ee133c392c58b00f6160c313927685ef16fc79a82f70b723d3c0c046b182d2162c0dd85ef00f6143c63d85cd018614be1a18d48889f3f342f791130ca60ad43a0404b8096120a13ac051060505a603d85b1089e16ca025c03d0e7209540dd85ef0676012c35886f302d1012e03d852f00960dcc2ac82748a5f1c940e0852e8e73095401e850f09ee17342f7833b0e711d562e681a48ddb09543ab8767007a1dec376807b06fa0dd42ac87ed0a1641f43c486ed04aa1dec1be807b007a0dd42ac87ed0a161d5c26984d1037631ec06146ed807a12fc37687548f131a6c19d8fef048218b23c3c44b08ad1dfe19d92948ddb00f43ab86ed16d51dee12a85150a1a17343ab84f500f61d4c01e85ef02721dde19d83048eaf256c83e81508a5f01ec30085b91df20fda0ddc3410b1a423201ec1bb007a1dec3bb41bb863a09543ab81bb0a5e151c2fa8b230e1a430a3b8c03702f106ee18e81ba8e8f11143a941bb807a1dc401e875704aa1d1c29a81bb06ee2c9a3a3c03d0eae09540dd8377174506ee3ab874704aa1454100807b040612c494f850d0ab21d4c151812d20a2040c0dd92948ee31dc447247578eae00f45f18535166d1dee2a3852f14311dde53e853514391dc629a888e8ecf17c403d84f320363f3438991990eb71d4c30c835d08111d563aa87578a5e151c5994755986a14d45a64753a332080c017474d896202723a4c33706011d1e01e84828e7b143429981768d0f02f405582d68a6717142e685cb034a03c409f80bd037e1ac2241c4830bea14cc4a2853716b5120e2a685470a6a25fa04ec2a3257500f601e8687007a095439e84830b621b2404e84190b720b5479c929f00f63cfc061925309760f8238fc01906fa093c360409d86ee027438f473d807a1a1c39e47438446030a39ec03d08561cf449d85371645093e94f807b0a1a172c2e2824e890700f434384828e83002c2864729a6da) (ReplayFast.packedGroup 6 0x17e438487010dae39545cc8b9716422e742be87ad053e2df25f0d2e303a61274364907d08162e4459e8bbba5f21efa5adca9500962eec19d85b50f9e00945aa907d16b52eee80d8b8b00964b8c54a904920fa2e445d5ca29063625325d0c4dd252210642db4b91893a1b249ae8f5696e310fc24985f1026a47ea239c43f207a1a9c5b8430b88824d749c184a908ea11cc01482e106152e2e89e928a9713422c13e843f091e2dc604c8457021d2d8e09582608a0348dc280830096b74b8c0dd833b0d3616d411384d7247e4aba0bfc13502fe4d3c01f926096ab31ec92645578aae143a5a1d17324de173428743418b8a173419d83410ca50bfe09a849705fd2a5654a8514834b12bc0d24a9596d2406c754929b0a1e40fc00e8a9482fb074c24b813502f904ae095834e950f121c601461f8c3e478236ec7b30ffe1b72392cfb7030118de392848d0c6d01c6038882892a74b841a78337018610c4364909301d10a2e1a7830103a6073425a813e8097012c2a6428985120a2a494c93d090e254a376c6ed16850296052831b125102968a0890e8097012c0528a8682cf0c544f240a580962d5405286c9093a074c366862302ce118a5aacb55062a0c7c18d8847093a074c45f8b59896a27aa5aac24f093a074c45f84b51646243259fc0df00f217ec03a849d167d2d4e2628628968724c41888916967f04342314b3d869e070c26f446b839a11aa59dc5b709d20f343f8c1d5014102968498f1f2595012e2a6804b20920b4405291990fe1012e025901b04aa12145958b378ffa12dc3df91c50d752c8e1888aa688732de42438b1e809709540258b230802406c21c8b2a9667026436c4439896a48f43808e55166610e459b8aad062228b259bc57b0eae28941888aa496672e845f48baa96572a9c1888a26964712fc80d84b9163b2c7c5c58b8916f215ec3ab4b1ba35a29c2581c5f5237a45820f7c1ef1e064a1c1a743a987522d0c245888e95f70d3457d826102e21172573c1c915cd2bee1a68e7b04c12b9e0e78a9e8367060c0bf81b3028923ce1ed8c71037223cc206836295930254927848086171ccc1854289848a0a2229bcb6f16ee252c5b9853716e12abe1838bce82cb059482843e587ca09fa1a1c5ef017a0d0c32945518ab629ec2a884e8953f4df42c74a9586d24e0c0c580bf07c502ae05591c89517124c82146518ca235122c7c5910b1e030a196c2dd06592a1e554831512991e9e82687a6950b0f6c3d04a83817e062a540c5e30a3d29ee2ad83f294d737d45b347678b0a344c30087668a5f17bc2974a5f83d60642528c37b0a252906049805a945f47b49ad451f8716147a50dcbbd17ca0e2c59c488d9dda468a1f0c3e1111928661108223110528462ba856f0b223a9a3c9c5ef0a020c120c8c22d03221e4a107ce5d041e18521f2c2791d6202f4060859107c927368af80411e8e02441f780af22ad26be9c18b68933b0e346af41df802e077a4ccc4c50b050b4e169893e8ebf346c3af497f814215c24bdc16d06010e1602083f683bf009c1c292b081a7077c069802e8f3b16dc89182608c7317d43ce8638868317bc1a08f28855f0adc157857092b70884258477389d60ac220ec7730839253e2768520928b10640dc40b78b0a02da4a1c26d030a03aa4a0d19526b924fe92783a6927735e463c4365a4d20d9480b492da3ae2faa48fc363015a23cc0f849158832137a0a4c1550292318a156d2f90559244e83592b50b6123760e884bd01421d9a44bc765112e00b446e49119e9639cc37848bfa4a2441a3f8c22d04c5147e276851f0fe214123d8cbeb0f622c2227cc8bf22862f821ecc4f901a7034c1ec48f3815a02bc2cd48dd89f2223245fcbf122722fb2207c005081d0ac62ba82b10add1fa63f485470a82237245dd1950d751d76252875d0955225e7498fd30eca03040f8488da4aa15ba42dc02b10b5220e13c800290b70f7c9c1484596da2dcc5b78f0716ed0f661ec85749017483440088e2900f2e5c5cc8b9b20c22e72351c3a11c791a5e6ce83a11b450f1e7c986ea86b3123c33d83590d45076e1dd81da847f317c11f86968783102c21b43bb818202bc16b43b9898212f426d4235846a317a1dac3b507720f1c1dd83c1198506666e48d7b033234da31fc63f19090f0e28d85b6877b1d947e9902c876b0ee41e183bd076a334a1e1ccc7078638e23f9c821091a25d23f2cda51b36320a1dcc7e50fe60edc1dc8cd48fe733441df8e48846b065411a86968c7f369c1dc8d9c82af18fc0b1815719091fb61cb906b20590f8697283e08fd323c429e88de8fa71f5c1a746ad8d5a1f4a001c0030ae10ac615882788fcf15c42b9808b03bd1f9671d8e37078a3312235c1d50b05015e23580568fc72cd45f547d7815a02f40eb4387847e384a183c3871a89024e18380928fa720ac24489648f9b039c7f347c59932067c63547b184de270a3d5c2ab0b2d1ea6454848d16591cd62e485590fd91cb63d48735090e1cb204dc09b0f562de23d3c7a721ad1eb62118b7a8f572e4458f918317111e9e1bb8def22be010c04880af01b60f9c756405f80be0ed49a247a588564d0c1e68f088f3b123424388ba88cb1b1c37184650fad0d6e220873906b612ca3cbc29d0ab11d5e2ec87568f270ad430a478b8f6e435c81b810b021a17223adc1050eb5))) (q (q (ReplayFast.packedGroup 6 0x1c0c38484ed0d8e1b5c281836b141a41441c5811f0a4615e4108879c86830c7444e425d94460c7444a417d8096117c25a8a23063a22a2063c1d30be2125c0be92ef076200ec12e80c70d1e045a00fc33b0bde444c2c882230682007a495c57f023d216e364849d08ae10a44a084de80db074c24b817d25de110c0368116901b0b4422f833b098a1a6c0dd834f03aa138c40680690479117e247845e8a9b24ac8c5416782ce241a07ec0fd0a9a216c0e9849d0d92102c24188bf096a2caa4a9c32f05761f3a42dc85b0a6b14d4188886490b714d442647e1859e0b2425d80c28e5b127425a87bf0c4622fa352c317063a122c4f44535862e0c744f2448381c210da17bc02904fd0ade16782c90b32030a07ec0fd009617d432f85410a6a120a07ec2f701fa162c352824f0b320adc26284da856f074c15b46a585a2166423582b78c260d3a07ec0fd049e0bdc15b849d0a990ade15b85af079a10643f042b783a60d3c2748599056e1a9436640fd85a20bdc2a6872d0f9e1b242cc80fc8e5b153404a82d105ee012c5818553090a117c11e872d135a11044a981cd03aa028472e80068aa715e472b42f785ee093c0e9854d093a1b2421486cd0b32070435c424fa24a093c18f912685ef0b4417b848190b6294a17bc2d100962a540e987cf065e12041d38553090a15344b38953207a04144d482f7156526a675f8715170e26cc0c38a268aa70b443e7832f1e2a153424e81c30e22154c68d89a8963b0c445624a9585a2012c5818a95164e121458e845f047a11041a48952963b012c2fa8b1d0cbd2c9e1978710963b123444a4a9585a2294e2db84e5069d08f622e86a7047a116a42dc3a70b6e10a432147878882216a221c02b0f0d016622180588e7b0ddc39e4a01867645521e4c0c1079103760b880dc823f176408f496788820b442db84e11176117248ec26f140119460f4898b0ca207dc48346518ca209bc4fd476985b20b6c48e42ad88820ab415a40958ed2441406b9359012a4144185494b869a2cea403c0e124991f862dc859909b51f4e9c38e0c8f6b108c0f447ab97022ebc5d38b2723062e8a3aaca25090e2832383c7e1090e1ed234ec5d10e0e1172288c7bf20a20a8c25443f1887e124c1f84457a0fa2e2221cc69d14a50bfe4b3831b14ad0b062e58754854b194c3d587d284f744ec0f4409b9d5e0a9413d80290611012e02582c1203610e440385f50096406c04d82c10676444c34d82ff0872115c24288b9069e14dc2888e7e88af31b45da8ec724820904923443980960b04889833b203610e417f804b013612142fa845716b622e222bcc6d176a2d545a142ff8096406c04d82c1097e444c19d845712960bfa22bc7cf0c6d10e64a5836085eb10fc1ba84570e690b0602582f50136121421c82c111711cd61be83750e6910e680d809b05ea121402585110a6e10e23d4c25d030114de5dd935c8a2310fc147926907830dd422d42c185ea0b0404d84852036012c5c584730c6d0bfe5c6804a85eb026c2fa82f50f5231b217acb6b01360b0424282f505a20b3c1e08f2a85eb406c29b809b0096121416082f503a645cc16a82cd044e19e479586cd0852189481f812d2706137a17ac2ff02fa0bd428842c18582026c242804b152a2c7445cc47311712c7604d8a950582012c5c48636959307349704a958582026c242901b00964b8c5f08a950872187e220861e950f2a1c5a84a95851e2dc48b6935c85830b045b590490096026c24283b10f5317d412d84b50f510ec60e984e9081610dc0708125261e0982160cb6b0096406c04d84852566074c27486cd081612bc0968135167a0da41d882c10c461b7a4a5c2ab05a24ce2121d2390761031e36480e70781026e063901b0096026c1218807867617bc88982ab0ca5090e80d809b018e0aec20085f5100e031c1a38ac92036012c1218a951712026c0638515163a11044a584af252d2b2612180c7009610041b0832f0e22456204dc0c700960b4404d833b06c1026e06382d11756012c063824305a22a5480d8b890802145404d82d115920d6a5c6c34706c3143c123800a8487031c80d804b171a090c1b04b8d8096406c0638a9517160aec20085f5100e012c80d80c7152a2e2c1688baa97171b2483e80e71fee102c889843725160b445c88b7d848e19e21b0c33b22260aac99c82d1248e0d824a5d2f909650d86005850e861713a42479218856b2ccc828429f92960c6c51141b788da13a2063ca952036012c2fa829f018e0cec2f7869b069e0d840db82b50fae194c5aa830b09ae11cc23a904706020b7c11342b586760d3c0db91130bde2e2427285b90ca60ad4005801e818f0a7c0638b3794521eb618e889a82ab17c421f84750eaa05a2063c29f152a406c0258b890f5a2c74200901b152a0a7c5998441166e37bc82887390ed212bc5c5938309c600a41a78b7d04fe0cbc0aa8711114a052c0a780c697170a7c54a901b16664be48284b7d90660c744c54b1d963a2e32564c4af0aad1eb60258a95053e2e2480d8401209224fc5c58ac90f5a026e8ac87b30e121b5c513809b2275254e274842916791eb65998d3926ba4b2c7c184b712a50a7e54a901b00964b8c5ad829f067617bc889869b0ca61f3c1a782b520fa39fc0058303247e144c12581e2853f406c5ad804b152a10045f0907d04e2) (ReplayFast.packedGroup 6 0x2b4214cd1af13d5063614c818d06220fac02285d50c0a0e0c0f4938106d619ec29a855f0dda093c24e87a48abf0634188829903d214d4022855f14c114d63a0813c8533063418b8311062a1ecc3808e550e1218841c183eb008a166448685d5060e298429a8852831b06341f583830b860a6412781d3093a40c48e586ec8b8701141f5818d0abe1ecc3808e550e1218842ea85c2831b0fac305824f03a612740c68dc9032e379a305c38307d616643d987011caa1c2431080450baa0c1c2e1cad513d614d48d7458994720c6c4aa455f87061ecc38182d1085645fc2bc8ecd08ca0cbc0f487cf238d0fae0228381956e0c4451c430785a210ac2db8b3b0af214a424291d31d99091618381e8827b1ecc38486210e061b8c2ea920d0afa418409e85a9048a1ba2183c311053324bc0f440cb83a61cb4364404581960e0c27f830705320c441f581e907021104026935b0796157c24287bf22d229b4022937e87d70e0c1ed879c87030c4451d429981960e0455c8299090a4d743df8ae107960dac3ca8ade8533032c3d987030532268a1c0c75f07050c1e065830706220fac0f48381096a1104026935b0796157c24290070f7e0dac3ca455f8f661c0c38086e30abe170a1c0c381096a1e221c0c1e90c0a1ecc38189fd0d161d041c043eb860e0c441c183db0eb612d44fe83310f121c42183c0cb070613fc18383eb0f661c0c3808e550b120a644d291bf134d0a6637186c7053227cc0f4866d13c116262ea8abf133e48340fd89e687d7121425a86a507d64d7432a9169090e1b24434430787060f6c3ad84b509fe0fac183899e87d71c7c32a43078f661c44381832f0cca279c18e81fb030e219c0d087910f9d032e1c180cb049e0294135c42b0c523cac2bc84851cad032e1c182d10b12182c1f5831103d228ec220804d26b60f2c82285b90af245a4065830703e609aa3b9c63d090a29a43df836b0f0918f68948a6887d71624305838305a2268c55c844115be01349ad83cb208a16e42bc8e5d07d618f4183460b85a20afc1c145898706162430580a48b130e0c30282d10b120f6c3b9879d86221d6c51d47738706181416885890ebf0f6c55c875ba6ba140c24291708b13166431484bb0a5216248574755923a264a36dc57908c9140e22083db02f64e0c1b580290ee6140a347c42b129640c2328c42b01530f6c0544587897618a41ed84b50b0e162425385508c5310ac25d90050cc216dc1b183d309b5182e1ed836c8b8719c45034529839a1fc21c1c5c306222aa41c185c30a520c4455645358d92106c2d689530c15105e20b8d448707170c04d81f30a6a0c445568a8f0bae13b440081dd0d8a04141c18aa28b8728a404d81f3145a14a440086c513ca27ec51384b90ce228d2291cfa325d911ae3608d1888bf0884761435986b20a3a1c1c5c3087a4aea0b3c16706360c44490437fa4823b1c11340fd926a0c6c48d409b81fa026c5d540fd8136012c5c9840101fa121404d8a29136a2e5457f81fb09da07740828b6b0ffa2e1207ec0c70db603f404d837f17322e548a88703066a2daa1bfc0fd06fe031c04d82d10f7a16d48cd437f81fa026c3d640c78136012c0638b92858f0b1c53840c781fa0dfc063809b0f5a0c445908aa9090e41f45bd437f86fe1504004804b0ca90dfe04d8b9d01fa031c04d87b30e060cd636389b5170a0a660c3875b217103f604d8a28818f2dac04dc04b01fa026c0638299066a0cec88987cf05560b5c07380df0d923cac02d837f203e024a19ac299018e026c0e980fd00960e0c364840b066a117c59e868709bd117e24e88bb0edd0cd624e83350cf50e0e063829e8533031c04d80fd00960a6419d84c522261f3c31485af05aa009400b8023004e01d41c18e8f14810a66063809b01fa012c14f81d30d92127421486cd026a04c45c8919509bd05f60e98135092e1b3479540c7813603f4004804b02fa031c19d84c50972444c34d87cf076215e415d82c901861f1c3648483053204145138b870f8216ac4d981870de9031e04d804b02fa03f4063845f16da012c07e809b02fa031c22f8a2308d60cbc4d881fb108911ae04d804b02fa03f4063845f14461f3c15d89b116de2ddc5b981fb2291117e0e986c9093a102c2418181053204c445d84de82fb026c07e800900960b4497187cf065e0cec42d806d14462db413889b116de2ddc0fd88010d8a3954305409b813605f206bc0d7144d05f6291884d063e241a04dc09b01fa117c0be401f803e030a22fc33b07621a6c25c84c5097e007c3dd80c28763075434a417d87620c7445283b1063a012c44e83b1063a05f407e88330c6e07ec00487b30e061b1c400889e876328d4426804b01fa00240be8a2b144a4afc38486d701fa289404d800914622834516834189da469204dc0fd0012012c1a084b9222604cc2bc809b00aa194406bc31b063a207a04dc0fd068206ec26281330676026c88984bf009617d4168880d069e035c271846b04b61d7a1a0c0fd00960d041d8845f22b118ee18f848b1215117e02a845f0a470c6c18e881888bf00243aa87b3131628b438186c724110ec622f92b2868303f4004804b05a205f412e83b1068228aa1d8c3b1063a229431b87b3113e1c0c27686c70a0a07ec41943b18bea0ec431d8487091a21421d8c271146a1ecc5138a25145a)) (q (ReplayFast.packedGroup 6 0x26c0c6829d0972002414687b308d609ac38182bb01520c6c06288fa81531ecc3848621148616b4830841b015207a2062c0c503f6061c0ce8dcc831b12742e1855e819b00d4066818d090a00de19081d31e56102c1bf813502464bbc7b780368337121419081d309d21c34212842d02461c820c6c0cd006a0c8427f83830012066c3d987030e1226ec51c86c70c4242e41b58b69031a2f1423582bb065511ae0048b270f9d0cae2d6913101890c8619d869b098a195c3e7419b819a13fc01a8383179106360c682d1085648643e7851b22fd033627f80350706074c06684851e5612dc25d86570f9e0cdc2ad8f6f013611ac36f40cd806a12e427f8383045e051c00482e9019a17543d987030e121b8c310819b0642288c340826b053a1abc52181a103d219249c041a18f661c24310871101520cbc20d92f10f9d066e00484b509fe0e0c0cd89b104d626ac3d987090dae26e44e08341137d066e00487b30e061a2c36385d509fe0e0c0fd818721724834282880106d613ac5b782b1160e066c0d0832b12a60312158c3db1d561e7c158801b1e8d033601a84ff0706291c4e281fb096a002427f8b77053a2efc2ec920d019a19445f640cd80122fc40668be68707074c364907d093a102c337837f098a01ca1bfc1d3167a137c33c81310f51069e19d847903760dfc19a4035806a069c234433586761a6c73f84d707061a6c19a84d705be1ccc33c41a7806a069c1ff43358d3614bc26b41a7806a0cd4242907d00121efc3fe921306d60414316831b1b661b3c33e88fd03f6069c49b4335806a0ffc00483350f661c0c01a84410e3e0c6c23788fc866b00d419a83ff92d20c6c52c4335806a0cd447e831b13250cd6220907d00120cd423c803509fe081c04d829d222615e419d85ef088241f400485770c3e0ffc0668a688c3f11bc0fd86f51bfe16ac15d81728aef13fc103809b14da0c6c0fd89630bb21a3a19ac6cb0e0611bc5384259824615da01ac03504b22f0424285f5176a049609a8123024a131c26580c2806b096419a8bc100121ecc381868b0cee19943638a3b16d62c144de81fb030e00d4282819b179e13ac32c90188aef0cec20a81cf0d290cd612c8bc104b200245ea85ef08f2444c19d869b0af2133c32b834f039e163c1209237247e2d8c9c181f307962aba12cd07d066a09642bb8bf5090e2d122bbc605090a1ff408584410d4e1efc30f935d0cf208842bb425989fe41f43748259150d1ba683e8705150d0cd6374833514b200243d987030d8e27240fd8801182d0cd6374907d066a1c7e00487b30e061b1c514850303d2013435d83cb0ee50cd600487b30e06110423786c70c0a0cd4281871f25c64784819804d139d1c7e15d82d113a241844e746e9a0fa1ba460e8259a2260cec34d8e7f09ae0d3c33c81310a5e0b44110825904821dc4170809b021a034a374c4ff20fa1c143748a708e0b17bc19d869b0d06133c04d8657053a05cc5b1822106e11ba64ea8441001211bc38186cb8bf21764601466781ce030c21482d6851b291c18d895e818b07ec14680c50cce16ec382446f8d8e061c8c990b8831b125c0c6846e88bf0b7c22f46b39e120d8a347c5f9241a1c0c4b486c70a0625c2326c5f90e061b1c9c090b903d118c61c58dfa864b112c19243cf879e0c7c18d885882e70d3c0b9816d00d21934182462d8eee2d2a133c62d04ce1acc318407180e20c7c18e891688d311a44ab420b804a005c105460b8bf244cc2ec911e8bef02f405f859c8b4704c40e540bb9a8e02ec0e186008a8328ec18e88aa8a6b22a418e8a38892325142b743838d0e0d3a15bc3bb1ce10abe0e182af06890a6619f833d0bed0116022854109fe1952066ce590ffd011606682990622011424882b70706484c2648a5887070e0c2cc8485062e0c4427f84bf0a6a214424386548a6b12fc36481d3098a130c21685a2856f29c427f8655090e295c25a8a64819b0a6418885db0706124406685f90e061b1c3718a590882140c0f4938106d641449ad83cb0eaa4042066c29906220e0c06684b909220c5c18a890d0972166442986c9098610b415b40cd89220a64188804507062c0c2cc8a65053a110458d809d0d92157c06682770976156a248c299062228ec2488299062212e451c449185320c440228a4688e3163c9bc4299853211c429a84910706121456685c387b64d72238c299159a0a6429a85c308e2124627f8adf13da2a442488417134511c61c184c90a061b2c23892cc8b870a640228ae48a6b0a6455c43eb87b613241e6c6bb06dd0a661e6838307d60a640e9849d0d92102c2168535097e13142cc85a28a6b0f3429a45a3856e08643664535808a2b6215bc4c50b460adc3e743eb956e0f360228383079a0fac29a855f893a1b248b4935c8a6b12e458143eb808a12e458e89f6879b0e0c1ed84b9160627dc58e849d26b906362159031079a237202fc49d09d101160c68311008a017c52c418d80be0114566405f80be0634242838307d601142ea8535062207a42af81d30d9240c420d923314c1157e29a8311062e01144294535831a0e0c29a848503a640c402f83eb0d92106c02289eb15a6268456a81fb228914d6022829880bf06342428383008a13fc2cc868f0a6a0c4432a8a6100be297229ac383031a12142cc868f008a13fc32a8ad500be) (ReplayFast.packedGroup 6 0xd3c17d8266807f0b4483a815f007e09841498529261e0b92149c22305a216c41d384e525c21892133c5d10ae20bcc294834e800f13fc5c78441096e025400282671cb61f8400389b682d3000c066811902e60a4c2f8843f18362e6c1ed847327064d6c0b48475053a006494a82f106920b947b78f8f07e50a4e60d8b9b07b60f320b9c2930232239c47a85dd11660464473885f11aa2e2442188c91146224446081fb0c5215e40b9429382320a4a14bc1fb02e50a4e478885f11ce23d4293884303f620043628e5517d1076694081c1015105ce295851e819b033404580850046005c0128087000613fc0b992c503a64cd41068195022e1aec3f541738232033400187f4819b076496280cd000601b414982d10f9e4b8c19b86ab05a22ce452289c3161208540b98beb0af207c48bf83a70c490a4e06681d906424b14001828d89fe00145f98be517de2ce42bf817284a30c8426f4221866e156a10ac1fb082d05ce5f28a45138605cc5de41d9800603340c3c11917a505ce0fd8a80827b0e5c12883f4819b13fc1c180cc81a704c435440cd8006033406982d125c616d483e83af206602a460d40d3819a04340018147045e0ba4191867f1dd61a0435780d3027a05cc2f7911306761a6c12c824106060d0c3cb84d682e70ebc2c981c7021a0ebc11784ff05d2001460d879706ca391414b8e4707ae0f4c15181d9044219e47098657042a0a4c71340d3819a042c0868003027a061c1ec80d30ab205ca0c3c3af030e306a0b9c2211401033606682d10b6a05ca0fec601018644fc1b1417385a24b8c6d88ba0819b000c1d784ff019a051c11782e906461a04357813d054e05cc6d880050b26071c1cd8e4509aa414414b836b0f1e30f2099c18b015103360fe82d125c604cc0668ba083fb04f40fe81739b620cec34d817309ae39fc098877082e71a6c19d85ef054e1ff4267865702e507f609e8db109aa07ce1ed86b71cea0d8a0efc441072a00420d8c4ef03f611049ad8b1107960b6c1378507226900466388011206a1adc0de8398830f0e54479417f94d631520a6cb8307162e9209ec3af00062e6a066c45f087e124c545844302fd02a622091e08007000c05440358ef20c743984003800600d469c8737063a1df201ac03509fe000c00b8025041a026c0ef80cd20fa34e4058808b1722016c24387d8819b13fc00b8025041a026c0ef907d0d92106c058808b1722444c19d857909fe005c012820d0136401469c87d91a7200242ec85f90e061c2438086210d7e16a40fe8a6108de1daa01ac0350153000c27f8017004a08340ef809a806b000c83e8d390f71000e00180350a6a000c0668035015212d40d840cd800600d429a80a9096a02a40018035019a0c744c68009097244cc38186e31446291c4fe813d03d2288c137866d240e290c2bc8628827b12e400485f50b0e1c4419788f3252a172c9409034819b12e445a8835109e00243d987030d8e07ec0c388010299000e01a8003090a033409e847306fe0c7431d413d815213fc103809b006a12e43df935d0b8645641b583cb04f61e141e740cd8152000c242803509fe2e2402680cd063a122c52440cd806a02a4001848509fe01345c488b7090e221a026c4410f7e1ff49ae86a7009200a4106809b07d213a40ea808104462bea001c4ff009a081c01a80a90136000c18e831f019a002414684b9096a456489989030e061b1c3718478809b00d4054801f00060c740048b8922661c0c38486c70dae0e242ea804d1316263c4c8850303d226248c18996809b00d4054801f00060c745c48389001244cc38186e3009a289c0f981e9027a2984168842b0db616da09ec66d027907ce5138009003e2e2489987090dae0c1c5308a4914ba0d04509404d8012007c5c491330e061b8c363804d03e6351440081e90a0628b2026c0090136140c0f4804d0d760f2c8948a0520210e260048003063a44cc38186e30d8e00d452b8a650712176451a8503141607a432684ef04de0dac2b2905107961aea001c035001213fc00180cd04e614bc8ac85d50f664834381827b0d8e141428484eb06d6081c04d82b106fd14be01a80a909720dfe40f831b10a509ce0fd920280070dfc01a80a900121ecc38486d70e061b1c2ea8003171220cc41c88370a0621044189183107d000e00487b30e061b1c2ea801f171214bc42981fb08de20042e385cb0b9e09cc1118e5b1016227c18380028a5f1ecc38186e30d8e11042378849109a11e628181e909de013413792250d750dfe01a80a9003e0dfa1c2c44120ea026c2158379070a027a00fc4bf22260cec34d84c50762266400f437f815200d4004838910c22e2430587031196110423740a9815200d42a040a98152296401a8367863a2312195c855063e243a146c90d063e214a054c0350bea02a42f7833b099e13241b78021060a0b842548048819b0334417831f11ed033618d831d101d02a60548485006a22e2054c035001202a406687b30e061b1c281828d10760c744c9428d80121ecc381844108de07a4026935b079618f2066c035058d02a601a800909fe026c0f9868320ea174c1068029021e0d9c8284035819a02a401a8589033b074c364907d093a102c366813100e6137a054c03509fe0334103809b096a063405480c58f120c6c49440a9806a074c27f80cd040e)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec65080d91bfa2dd41d6813d1bf5014e001811900a6001c03b804909fe057c522813706b20342078c53b1bed014e02480770232001c001815f02fa03c491184ff040e074c068805282bf01dc024800702fa001c0248003023201dc27f80d1051904c634392e281a3074c24e86c90d9a102c0988b9109be06348ca405396ea0db43778053072e37ea029c0531b9a167c15f836d22fa057421584db068e15ac6fe81a3037a37e46f88db901a20ff414d842080ef000c08c8077000e25d42a28b4e80ef04640018a6f00ee012408c80070006069c5e9907d13a62c4410a8c3d1836055e2208b9b011b004481a85cd0b8a069203bc00302322f4c001811914de01dc001811913a62c4410a8c3c80ef000c08c8007009213fc911820700ee17bc19d907d066a11040b48b9a80ef01dc0828c1b173636c40f940779ace306c5cd907d03bd012608c8007000601dc48c815f00ee012408c80031489012608c800300ee055c4cd8007123201240fb81e9141213bc9b086c50d9e1b84334856505120f2c0468d81146507de0ab80770092000c08c80071232266c0fb84ff14fe2e2452a82070422099a0afc545143d055e03b8003023229ba03bc007023201dc078c4ff022901de08c800302ae0c6403b88b301e201240ab81f906320464001815f020a422c00181191182001c27f820704ce239c108c8970c6101de03b884282bf07e444081dd09da239a0abc119000e000c415810711fe07ec49c81dd09da2602078c0070232000c119897480ef05cc44040498232000c03b8a4500ee057c0018119000e217c27f8ee114c61ff402480f11e3e055a03bc0770632046400188b3023201dc18c8003000e0844139853f03f213fc14082728423094c03bc119000e000c4ae800700060464415815f09fe0844148908b04fa01dc087853b0272055a148c8ff09fe081c29d81fb128e1ab46ff42118232001c00188ff03f613fc103815f0232001c00184ff0a76251c3f98dfe82bf04640018211148a08440af800302320c64459421182be000c08c8273000e0844133829110be018429f84ff040e266c0fb82bd19422cfc6fb4291800604640af821104e614fc00384ff063207e4140c20710860af46fb8b3f0d0e0eec07182911eb634740ea819f1b99057e08c800709fe14ec0038119000625ac49c84ff040e246447f81fb1056041c10a81dd1ace2614275815f05622542139ca89063223c2133ca1f06322242108c0030232084453782538232000c119423d94de08ce18c88d484230464003800312e906c6000838d050e35a209dc33902760c020c3c273101e07e441740998132094a066c02905be1e4a003c00309fe03340038017004604643a2878d0f46043c0838085002e02240128087266a1db410681951abe35041c683270696358a0b9c21511d905a681a84af037a03bc182414b85a24a0c822413fa2260cec34d82a480d31a6c26b403b89522502003c007007604640018bc70006033403484b5019a000c0348b7509fe12ec25b813f066e156c06181d50e3904fe1d884b70186195c111834f051600a400c8091041a139431783f680d313fc5e98ebd094a2f0422384c909fa2f3c5ea8bcd27060f2c8c6403b800e052c04780cd000605cc5c48b8f003e00ec16882d3159207f4033c0c109bd00ee27f8b8f003e071c0028c2902d20a0401d832f066e0ce4304855b0e2a1c5c38c81870dc61b5431085ab05764874108894f18a227643368b148077007c27f800502d20a0461481c70b2608bc174840f00762b2403381bd1b9500ee27f8b8f003e164c207800502d20a0461481c7045e0ba40c78dcb00ce08cc00c813f00d200ea033c2bb251a16ac71186f7064e196c36a8b1515fa019c586418783aa0c2a0b9c4ff019a0ab425b801f02e60b4431482d3159207f49358223051600a400c820d111905ce27f8003019a12d422082ad003e071c0028169050205cc1978337067218242ad871508ca07a423789da82e712dc1d8817315921d0c90e4173896e1f820b4c9df18b22a3410a8b188297001c06680030296046460d8a6f099205a41b7414b8232000c0a58c1a82d330f40d889d28297001c066800311aa01ac2f8800314de30f422084ff0cc61a0c4e98b1103f606c413787fd1abe11d40a58d8880d711040ec84a90d4e1adc0358eed009d001e0668003000e007c0b48bd317823af426484a482d3033400f80030232306c1f58b9a800f033400184ff000e061c08c80d482bb02bc1ea842506c503565ba82cb178e12d408984a704b6161c0028d7a800f000c066817302d2001c047c49b1d79001e06680031712001c06a84ff011e057206ac2d1085616dc294834f02c6146c22083db206a4d6c8ef928101aa0b920aecb89000a07bc119834702ba256c91f423382c60754776862b2439058e1a792e1066e156c18586b282bb0b3c1a680911dda015c0ae8e9d08c105763e2816302ba056c6f3815f1ab907be220903511e6170c27192810b8a4a540f78232811f2e241bc823d05a210ac1d985b7011e14a497080a0847b006401d85c70b96173c50c927080770de4353809f008213841fb4007971e110427f823d0076001c16884e10b71001e27f8b8f000e00fe10685230052043c828403b971e41d400c84ff088208f49c1800705a200fc828803b04c2396c14985290ace) (ReplayFast.packedGroup 6 0x4e4587408f8076000c04792c507062f72047c03b0006007c0478cf70226007c08c80d5094e096c0d3408f8006023c6268c0700d630845cf829d096e07bc1cf8c4b0afa2d5c62480050b260892046c08d17c9057619084f302ba23cc50c867904a100de0e9849d0d9207cc01b84b70882068c3f084830b8a1c943e741a7838e164c6be419596ce304c62a9259071638820aacb6513ba30446298b1718ae04e61c5819481470ddc8f3801f09e6028c4418049040602f4010856c824b2cc45db8bd708462f6208fc12511fd014e08f897c807700ec029847b0271016e4a4831b1441014e02d803b0232000c0298b4880b7055409c803b0232285418e888900b641f4597405b96962d3402d8b51034e12145da81f31641069e2bf80091cad055601d80031691052e2fc87090c42107209cc03b02322d3a046c7b11259016e02d8b2e809328643a488828077055401d814b009241f4234404982aa00ec02481390232052c0d3846900061b440de831b011a29620dec0030da202344b4414b86560c6c18e8820827325cc18d8a6c807704640a5803b00a706ec09c81bb00a500ee0aa81df0006052c168815514ce0c7446685b5186600245fd84870f661c0472a8c1500762f2a0a5c155009204640018c2f14da0c7446981bd04b2052a0dec1bd20fa2f420decc43186a175c0048bff090e1ffc38486d7230630ec60c82110096080c10081e28297016c5e841338806260a054c959063628f2046c08d0096402483a80a9047204ca054c4a9021e1ff2046c4412572023405484a8827b12a40f94053a3320b4482285b9081a014c0f3859d249e49ac111936d02564872029d04904060b442dc8f47027a4a7c822919903f2014c0a584f307c101ae0de8a7880770464168806b046600ea035c2d102aa046400182330952170c03588db11c24bac46c421189e623ca0f1c4f309220f7c0178a19110604b43a44157a43e0fba0aac049023231040aa81bb023225d40d3823c82ab04640018c31009231040ab81e3042205545e942118232000c61881398be20b4482490450b72103409c9153089213d41fc8409029504e610185f10ea61564389813924d60c120abc119009231040f1821117a630dc4ba8539180231142ef89d31622055c61e858104de13c48c184ad0ac1084608c80031862084409ec1f70279078e08c8c1a82ab111c2f881e302aa11d48a982c104961572054c7a7047240cc05442398672093433c85bf06c108468cc84a3176a0b4482490450b72080c7a381f913860844119d2e3174108461658113072107e672e85690666497a09ec2d1208a052c2dc924d081a04f421a80e105f609a20ddc1bb05a20cec1f6417789e64a8a029c377023501260018053045e012418d832b14ce264c1ff81f9042229c42f7846902ee2eaa108c2bd0636152c11787b320c21c240f4862123e615e40d28baa83f312149098a3b03c70bd43df417782461e2a09fc78b00950126029854b0232000c11e8c3117a608bc2cf811918362e6c3c580490bde048a092c99b0632210a091c44103f1012611783770f1605dc7e68f370091047e53b831911bd014e08c800300a625d44b6890f063a20844ab8969023e41f44b0411f8882167c098890f12ea1764243914f0e121b5c4b78423023e25c44bb84f31f9a17bc12581e30d69047e24385d9229e1c0c33b857f023e00c44a64053842217c4120859f03be048c19d869b04b21324269813f0cae15045c28713069e1cd402990ba8247167c120821103be0024119823908be048c13c8bc1024a121426384cb0222166c0e7869525aa0cbc38889d518722c4c1c98c3e84730024163827d08fa15fc72b42338b3e090410881df20fa0b1c1198b3720fa11cc242800906ee42ec02984c70996195c593834e84670d9c52c41df8006299c18e81df11990846120859f0232094c119911306761a6c10884cf0cae0d3c02d8bb5137a15045e68b0515ce0e4c5e7405b80b60842119c241023208e45da8233229e1c0472a8bd517d22f3213ec8cf063a29a211cc2530482046426a827d047200245ce8b9516f615fc2438e5684fb12a40f9806b1135094e120800314ce0c74466825317961c1460a42538482000c5fd800318661764243914f0e0239545f48c2c848304640018c310482094c2648c1a84a731145e98c370afe306c5cd90bb087e17742f8813d26b630f41e584f10fa1090608c80031862306c5cd81f717a508e6220837708c2479c14e82a2846717642eb8bfc80b717bc889833b0d36133c09e865703ee14dc120805b027d084619d869b00d239fc0e0929725c1082e1bb851483f341d48d541f786ee479c14e851083e701641af87472571077e83e8bca837b238418e8c4e834b13cc63841a388821efc35383750ab21a720cac26f1c410406080921f0a1905a62bf863482bf0784387413d888213cc35a878704961562068d26d05f2006c0148c6080ef089c21d80f880b725ec1a740539d2e452c8cb40498b26071c70983870472335c73980078b26071c71340038232001c00184ff0092021c00b8023010a1d643c6820b063207e43a2805303a6065408b8d390fd5014e00181190fea0126001811900ee014c02484b914c50126029807700920464003800309fe016c262869b22260cec0e984bf040e488c3e7807316a60aac6ec86170d92)) (q (ReplayFast.packedGroup 6 0x2401e82710bf21c2436b8bc3053a00f45ef81a10249007e01d8031003e12fc889833b012900c601d804d000e00c4029803f013640248ac800900aa1ecc381825d0dc611041c283cf27063cec1e5917504f6154c3f34053800e00c401d803f009a12d404d900900a60156242869f2565014e001805501364024038915900121ecc12e87030e12110483a86e30dae4e0c2aa8f3b00ca078496a84b71ce23e74145404d8062001c06b803f807600fc25a8003000e00c402a873d256500fe01d8003000e00c402a803f0066162201fc003000e00c402a873d0b1100c601d800700620b44564803f018e16e4488843101a900fe01d903b006300ec02684b50076001c0188053009a00fc00485f504b612dc36e87030e121b8c36b806b00ca2dca035c4f30f3606e2029c03b000e00c4026803f018e002425a827100a614dc24286dd0e061c2437186d70f560196032831d1316289451681e90846049c4fc40659066227c450812710f5014e10084f3096e286444187e1015a487201fc0c700062db483a803e809b001c0188a27063a2262018c03b00a612d401d80070bea014c0268031097612dc32b82110b2601941a783370ab61c72032c65703aa0d24061822305160bdc15c40318076001c029804d001207cc1bb81ef090a414413886dd02721aec38483cb0dae00c4032843900d60c7453e8a1d230607a2035c8e5111e460c475403184e212141bb803100ee0c7403588c280ef293c0a581e880d70c748e588bc8063121436e87090dae1c0c3718031251e0c7444988ef084623a2018c6dd0e02395438486210e0619dc0188b5f0b561be47664031806246fc0f4403188820c74018892b2396238a026c053007612d4001800700ee000c0038685074617d403580530076002402681ef090a1ecc20287090dae1754047831d0f6a29ca047c8db23062362029c03b000e014c5c4853480a700ec02980070a6a0ddc051821b22be1e9c7e88f2502c5014e029800680ef1a4c51e40538006231c18e8a5a80170f6c92940078076014c04780070bde131425f84b922260cec04a81d30f9e01cc15586c900ee002c0d78302812b17bc06692470a01019e06f85fa800f023c01d800702fa019c01d8007019203440478095059a034c08c8b7481a71b2424e8b3f01a6199a068cac90f9e0cdc08f40c980ce00ec16a86f0812b014c033803b000e023c215808d0c3a03241b180951de610442d184da819300ec0478053000e019c046861d03a604dc08c82d5127e48643e78a8501a202e44ae408d88560fcc208808d012a2df426d409595921f3c19b81fc811b0b543e4893e80cf00ec0478053000e008408c8b750076023c0298007004204640338095011a06ac1a9812d0aad0256048801900860d4a046c03b00a6046400381d3011e00840338131011a12dc10880c317e60cdc3e783611eb64024739923f03164e0c11f83cb1c2902360108bc680cf023490c40218262074c364849d0816137c0c681a30f9a1b3417e87ce800f00ec0038b890232023c029806716ea2e2408984b506a200841a98499012a046c28680430b9102562f8861b00a23a3409d8303044206da033c08f023200ec0038b8900a62dd40e68b89022617c425a818f069200841a98f45093209d408d402185c20c92003c08f0232001c459895d06322912003c08f0076014c0038067012a0d1c029808f0042070412383008043014c0478020812b2b241a783370192025408f843101d203c478f909320a1047e0618429078503c6218830a81930d3c19b8ac906ee07f40b1800f127d019e003808f0232014c033873d068e03244a881b520c9019e1a7868700430d3c1b08247201212641844007869a0d2404780530076073400381d501e2047c29980211a0a0c040879081005225fc1138b3300cd047e01d81d5039a16e421484e70186117499082b281e30754215837707ee055c77987a6800f00ec0ea80530232023c07881d5023e09cc15e807904ce152c1a6800720ca13cc0af901a81e320ac48c810709ca261c4c0894700f2405c298873d1276024c0d486ea80a7023c01d800301e212540be805281e300ec00180f10972046461040f1811e03c41038003023229dc4eb8c0712fa312408a8b5703ea244c3184197a4d60d3a0cad2190d65055e2158529046d03c60018119040e29dc4eb897d0a7631246278c4d03ea0af42bf80f1056e3802019c48f006502861cb92b502ad023e01d80a1011d035621487288143115c24a84b5178d023e01d808f05a22b240dd90450b7210a421880a1018649ac11187cf2439023e047803b023203545ba8bc7097202361088beb16722fbc5de8be5011a12b42114155894e0b2c12d8113034d035608c8037003e03545c78155056a071c1ad818514662c045d289b717520b6c34c4155823203545c78441175a00dc00f84f30fda12dc12587e1159205545948a33174a2e0c451838b0a62041c6bb4155821e0084014804881ab00dc00f811903e60ddc10d80a323ce3f643d381c70b2609fc22a81950b26071c06a8a55138e303c6058b0d04de13c416d8daf0272065c6e740d5838e164c10d8fd902aa03549ad83cb027206f40ef8b5d13b22c54628826f1c3a158c1d283a1228d077e1c5918d16c106f66f0819f032e34cc6e28ed1206504e6272919681ab309c4e58c23168e) (ReplayFast.packedGroup 6 0x3cbc9a440d584de035206fc003008a153206ac57d0652047434885bb0e361cfa069c4ef0dce16f408e40d181a22f4406a85791476034c822895681a303540688bd50afe2f3206ac00301aa2f2c0688bd51572037c5e789bd160a1784198867281bf000c0688bd517822ae45b58b0501af178419886090e2a1a2c9a489431e4d03560018ab901a22f542f08bc116d626f4582833101aa182438a868b26923c9c009826d030a03ac5e740d596d62f0451d80d117aa000c55c8579034a2f3c2be8bd1208a0c344ab40d380060c3455c40d19476000c55c8311214a2f4a066c3f90ea60d4a064c3d51efa40b2062c0c5186d031e0b585850cc103166118a7f00062bb45d28be5031a0c3c47340b3878e0ed2054c00310dd028e18d89e881330c3418a8a54812b2594188890a811f102c350408d8b961734081408b8116023434b8da6811b0e941d58d988117368c6cf83b71b2d022631f808918fa14646434089878a0efc6cc402b8046487c1cd92b5005605043f24087829206c44ce408580364caa03dce450d46392a03bc2eb05dd01d603a897880d7488c035407580d61524911899a80e7146c0e1843109b901ae4be854913ad00de0018073006e48a40358b29006f01ac001865f006e000c039807506222a5a03ac03700d62ce201bc06b00e6017403a87b70dfa00240fb803700060c4454c4075800611dc0018aa1061e2242039ca0d00d6287c001865513c60c544828317109628543ba8009141d01c6001807106321912038c00310c60c3440b406b800601ac0388075061e01cc001830f153501d64428cad111101ce6568a9680e328546568a0e80db0cc408e406b8c061e642508b2e80bb0174001806a80bb0c6c001805c80d72a844a3830d143d0196499922b12310136519830d15610126024808b0b7216c42098d030a1a423c25d84da80930124026405b83ca03ea02ad0690b6501368b78d2b234d0126279808b00920134076854e809b101c21a4049880e3f3484784bb23e9010e0018044807f2b8c56b8aa107b612e425a84b715962bb41c5803f06da2bd201fcaed15f2167c0e281b909e62ba201dcfb307923a9a01bc7f514de1c2c46a8003238100d61868ae2804f10ec746402581564922010cc5f00420eb46334023873a0e6c0578108803f02641cd40178416012a003d0d70095000e01a8023000e02d405980b1014e2024001817d24820cec0884003800e00d40018023002e00940138119040a007c802804b0f85007e01180370232007a01bc007016a02c469c806909bd009e003803500064df401180b5016602c404585972226009c96281d317221f54062803e804f001c01a8023014e005c03a803a8007008c00380030f061d4418d87fb0bd6394c3f74023800e00dc013937d008601240114043816a02cc889833b0b2e0b443e74023800e009c9be803703a6046405a80b30162022c2ce8b91208a1f540118017022e00fc6a887071a221dfa01fc023002e045c03d8085010e00fc84384e11005009e01b8007004e008c00b802500061fe410687630f5e3a3c021838b0fba012683e806c808701ec04280891c3e34c41428dfa806f001c05a80b3006e4df402481350086444c19d84c90b2e4a5416885b90a1a39bc1478bc08087010c7a08bc08093001c0588f4300d234e43e54043816234e45b84037800e000c3f74035800e00d408c803700860c7c18d872680871d1418c878c8077029c05a80b30162202400b80250e9e0b5c10280b8806f1d2c391831d0eb100d608c803b006a00dc25a8b890a6a2f1a01bc0070046005c08780370232001c0218c6d095602c40538085010e075c40140438f6e1ef201dc007006e4df405a80b30162029c889833b0b2e0b442dc834f09ca075a01ac007016602d401b937d0b3a411408c803b006a055201dc0b501624c4201bc003000e1e0c00380030e760c749c640318086457a010c1931b6a064c6848d4a803f11a45e9400b893a1d3425883c0801312740f94007803e00ec018817d0016002401880070076007c14f86c90862034416680d2801300ec01b80070016007c0248031001204dc215808d018a1874026826b08d600840ca404d8076007c0058049000e00c409b80c504e2002402d81330b120bfc2fc862907161c042bc816080433f442d1400b803e00c4098803b03a6001c00584b900e61b242c4400b8076007c01b8031000e0084062800b053d00fe13880548017001c018803b003e00dc010803f00161622024c4c50d36119a01bc031000e007c01d8207013600dc00180a8806f06340ce4031803e00ec018845f06aa01b2018c03b003e00c416885b908620342018c03b003e0c840038031006e074c026804b22ee01942428bb90efe01242c9927d09f22cd41378d23033e373a024c20109e601244418a19025a0cdc164812b1a32060a032c32104e200dc00480558bf21c0472a8b7716de2fa45b9404d8076007c1908007006209c401b81d300120574026848503361dec59a84e900a7106c919404d8076007c018815d0642001c01b803f84e200242fc87030dc600fc5f68be7138a2c2c0938bf0807f09c400485f90e02395427c8c88806300ec00f8321000e00240018383007a00c416887cf065e03441d385791d9a2f7a018c0030076007c1c18b6d000e000c01d801f07062f6c00183830642))) (q (q (ReplayFast.packedGroup 6 0x20c05f807f00aa02242d881c109c21b3400040c9810602fc01685f7122902fe03f8b5309022d4c02a802d01f60d3a045c5af069d022690c8f5709b1020e03f802d00aa12f425f83b9032e16ca03fc06d0f7501f62bc85b080db10ac03684b9098a4014016821680db00b4377405583a60002024c5dd0bc6304a00bc017024900b69be802d08560154024834d00ab0154168805509e600b40368ef901b2144c1bd809080db0154123802d01924df4279842b24ea01b406181c10386131426083b306ee015403384e901e20c0425385f30486072a036c2d500ab0afc01640498a5216da011c2350046319a016d01b0f4200b49be85b9086213cc076808f009100b60168347009100b6279901b20d215d2015c05525a9008e06289650716251a00fc1870205005e0a38016802300ac0008011003e0c3c18b8a6e803f000c8d488d48023000400f802b061e429446b830d1042233c011801111a213c441d806d10fd0046015801f061e00042fe85e90b8a171c85288c50022226a011c5790afe4114469401f800217f430185e9094a0004015885500060c4c487801f0b8217f42f48a4b024217145348603142a4c04011838b1b4614ac53392a3005a40e200fc00110aa00ac2fe85e91496048453490a514da034401b801f14b20e2c29881d91b4500ae0008003005601fc03e8ae280ff000c37d407d800600044f68a9b0bfa17a456385d30b8a171c56e90a515ca2aa456689a3023a004456d8adf0b020a5a032c003008a21ba016c001000647d4286814303523ddc1728e97035900ae000800310d900060018001005600b443b8061995a219a016c001005a32b444a802d195a42940008061116200e43774061805a00040308cad022617f42e98495114e22bc2cf80370a6242941c58835116a15fc14b88ad020221f47228d770b26035c0414061995a0004427402d800200ac01688a3024a40ec42f80611086237c47a88c91102224407487e902e500b600180010056228c092903b10be0b64016887900c312e4464402d910223c442186050bc20cc4464821111da4a14797873e8057000c000802b06222194015800100060c4402280a90bea049481d802d10f221ac43a85f5042221cc20091cb090a12d4397825a805b000c000802b062212e4435402b800601140548001005600b402bc4b910a500b6001884710920b74417807910ba17d443c833110a6084406a81e880572134000c02b063a0004001831716b100ae0008495005612d4531402b800212541878003096a2b5a00bc003049e49ec001824f00c90006001802b0002011418e86a513de27c44f489e7002e278c016844f22a21c2436b842313ca27ac17681e8805b244408d40018056000400189f5020e015c0898003071e2b2c0628aa1094e0e2c0168d7480af00040308003005627d40838acb018a2a8400f838b00ae35dc298852b15ea2ba416885c1253216e42188eec80af0004062802b00062b2c550838b0912018400f92f500fa116403f85c101262bd4273853100ad01fe030801f005600040018acb15421224062838b25ea01f422c8e95224605c4167808b0b720d3c0a78af51f5a0b146ef407d9b42054c0a78ccd02e23772030c02b0002000c1279279126500ae000830f062e0c4c48c8001062e0c3c50f830f062e000452a8121018a000c244838b0056007c03e806102b6022403f91d51b464c04667408985a20afc519407d8006031452a838b0056007c97a8da31b4246148ea84591512145448885c080c3031452a838b000604b46bb85c123aa2a22015c4a70596044c0158d74800304ac6568003156a000c656812b157a000c6568113025600dc098806100020e2c0168d770a622b02016c003243e008c95a839d073641ac06080bf005a050c116807d0112054c32583b718e501860018cad025604c401b8113026627c44f489010a720e2c0308d77004631e2099c0030632248a000c113000617047c780230002267a098c10713cd000616882bf00022a94556838b1aee35bc295828705062aac6b28d6b208a08040fc412b806e0c3c656812b146d04b601193011a7904ae656830f024228fc1c58cad147e044c3018003202e4c4c69e8da302b605642958c7f1b0633dc7b38e7b0a290496001824f10be095c43b41118222290a08fc0030dd904465188111008629d2088c3770222003c5304111822229b41bb87bf093a034a088ca6d01a603ce3d38377093a043402c800da2be02448b3800c81a7000c2274041808203ca04fc26f01a501e60018847023e049408e885910ae01e41688187040e20442968213022101e6092811f000601e42e0809f01c216e203cc11f024a047442b8859109614ac2768003108e1794408821300f219842bc85210da61b1c888882e80f3000c03c822b049202f40eb834e80f301e408e82070171027e2fe86030b82171c3ae8eed1d2a027a092c00310be093c02282d110ae4a842dc842f1dda046a08fc0030856047c42f9039049d047e21580f0823b17f430185c50bd24a8c252411b8006170412741198c4603da08bcaf715de15ec5794111a21e37b2084c4f10b0201b2081c83d10ae07d4411406d84de0b74036403594de00d44ba40fb8832184c93540f78b7239cc28740f18b6200e485281fe81d7044c08780f708b503a61ed833101ae15e42b9826d1d72) (ReplayFast.packedGroup 6 0x2ae2e092668147022c047858b005a01a419f86bc8117026c0168641011e022c06c409b8b8a1432047d045005a444c2cc808f01361844010409b80f2185419f80ab0cd5023e04791130b32169c82285ed02d610fc330804da3560132047d1130b32169c822801b003a023c1f88016811f026c2e28615067e444c2cc802d00f202ac04784d8809b012c026409ba22616642d3802d208a00ac68287a7012b03ec0264079817a030419e858d1fe101de528804a80db1bcc804845080c7148c04d406184023ac430992d4806b03d40974019806a0c54030806314de006401a831300c201041178003019601da00cc03506260184020822f062a03440e980191489018e01a831300c2028c02040618636018a01ac079012a1814058803500c22014036403580f208bc0018017006a01dc06589e6812b08bc001809513ee03f4031409580f212e403b4079845e025403c4035863600d204ac5f500c602c4076804080c700d4030c30d0632000c051886d00060c3418c8060806b000c186831910ee2b0c03b822f0006032c01a405f83a600b401b84c1097a025436f81810d8211fc02f8063086e1bf437f8d190a29018e0e98003015a039c078834e80bf017c37f8062812b3cac07080d480f3000c07d8ae280ef01e4189830d008201e418a80a300ed01e60018079012a2b5a03cc0030c0602c443584a100f103762f1829681b340e401040d7800646ea015c585005502fe1888ace816722a41878ab681471e6440280d08107028c61580830f322f22051ca65000646c2041c0b111950196379900900c9008685280830042026603b896a810700840018083062a025618d89ea8107000c4868311124d01c6038890880ef000c05f8ad6809b000c026406780ce026404a40678006028c492402180ce036401084b900061f6c69c80dd039e020c30a864701ae1334979914b006e419409180b302da01dc08d813f12a1020e30680d90fb6132480b85c5004207240e780dd1a7212e426680c30d72452c01b834d010501de001811501be081c03b80e31265020e0018083022a037c03a8207194237f41d68dfa8107020c28782291e760ae2010c02101b3429400b402189720084068406789720342010c00308820d3c264802108b6019c45f40218972133469c84cf09b6076c06c80ad00420a5403390508043405c01b84410006047c04986c321d2008206cc4cd1a72133c26d80370972076c00180c31bb2036408f905102f23e9c010d0210041047e220845926b60e5c049410d86d605ea084c5991a8e16dc294834f1d9e146a081c16f1b2903ce2688591082901961f1938280bb1b247ab8b9122d214da029c1d1085a017a006c0590f4e0ddc08687bf001900f6021803d0212121402e8bb316f2014c5fb405d807a04242428487165a2c7c081805381e6017201ec4850bea00f43f187bf0086014c2438c0506ee2dfa029c10306ee2c9201ec043021212e4242803d0f7e014c03283770a6d019608184871811014e2428109097200f43df84410ffa1004029806502163cac69584bb031612ca032c3a9005a18e2029c5d5090a1efc029863706ee019201ec109090a10042fa870d04b600f42ea802d0ef6014e0298f2a8213040418880031c9903ae10d89cc8147000c0518aca80bb0ddc3d3835f008e017205cc02d01a101760758462809f0d7c0254039809e02e400fc01f105a206c08f86331041007e02e88230006204c00f8039020e1fdc4124039821200e408f4109904e2054407800310260424412411f90560174021882280bb005c410805d105a12e440f405d9042047c40e802d020e177c40c805d0586206c24d837700b23f644128063083605a208fc82100e612544154107820e25ca063cd13018d00263db800881fb000c07e40498bae012208ec7b703e5046e3db870a822304445444107820e20a40e9811b0033420c25092c509d222fc73586cd003207040a2411b823e261a083c107000624c2083c30f122d01c600191e280bb24f4083890500ba127c03841078c06017602e89048207000c54e8a17061e0c444458b570f322cc2015c02b203504060808a6f0c0601e400841019452000c4f6831710aa010c53387810e1628ea07dc003014903c625f834481db01e430140b1828e004203cc49f01a101a605880690b31015e81b804a8083015c02040738bea005a020c041002e01b642781ed00da218442b807910ba0104408821d10b101b6036841b109e212c42a884d093613a41bb835f00b249a47b3806280db218442885df00f22174425816910b1010642a80411096213c03c885d10c2126c036885710b201cc2e385e908b621441b580ec80e701042ff884e80db213c020849b0e4e07cc42640419096213c430807910ba217c039885700da21341bb803310b221442bf875710a601040f4406d90be01cc42b884f0e4e01b409e884c81db14f420f407980f2213206bc4cf0b0501fe2be844c80831e7c2209051008240d202bc05710a901ce27f806480db215425a8852805b01fc25c807f00da032425b84bb255e12d402a802d0c4e16e42d98073069d00b602a807f096a000c01684e10862035445f800081ab3ef42d0402d80fe12dc0168f3e8193110481f40bf861a298a041d27f0a1d0136026895080ff020c2d985b9086201fc28d808980aa0d3a041c2d10192)) (q (ReplayFast.packedGroup 6 0x1a2c0098a02801b000c01b801b005200d40218c211396298c0fd8ad7001a020c58783311e0e0312006c0350036010c61080290a7a00e43f58a63139600445c78c1b001a309c10a8b0e807300d401c4043803600d404c8011006a006c5c78c1b00122f1a01ac381009a00dc018803513d62a9c18e831b10d6002449340358052151c0188311144e001c0418033149227fc24383310e2100c602292168053006c01880291852011460f4029806a00a401cc01b178d00a60188039005100d60148035006200e602280be806b00c4014801b1842006c04c803505a200e400887cf0c2616ca01cc0350036272c0fd8ad705b2020c2f08037018a2c3c29584ed03ba1f7c082843d2576004201ac01b183500c600d8031185200b460d40318052035c014802d06222b32014c01b14c2298c0228a5b005a296200dc6030036128424d80b31471006e07691b70201003624e837109f600a400d84c500a611c42c7800d018500be24b805e804f14c42a380c4804b037c03a401d840601da00ac5c50c1a31c2006c2770fcd001e00180150072013c017800d097e00741c087a70dfa001c0429266803b009c01c804f002a00740178031015e009475680d08063009c027800d0b320054017801d09a20d8c2098024804f013c00685990062009c8da84d0804f009c07082cf015a1654134402780720074027802f006a009c12180e101ca036c167800d002a0d44130819103d611b472f847d100500d600e803909ee064407082cf04d100c681c842f02d500360178039009e00540018031001a13d401a850b01a227343d34035800e0342006c0030b320034017804f002a131401a833d068e156c1e8861d0d6100d601c802d000600c401784c5001a013c27a85cb0b32005400e80430ca63a2c32b80ad06c61f3c27092b9006900c601c850f009e00e4017800d003a009c06882430b3200f400a8351080217d41018031094e130c26280250aa202b40488198806316640e980cd006205e40378e730f9e130c321403180b6496a013c0570f4e0474100923908aa48ea006c00300720054027802f001a0e04003c0570f16001c1bb80ea801b00bc01c804f003a402401387a7008e043c05184550019009e379802f0072013c00e8015004e08141bd8030805f000c01c802f09e6015c00a8380806b02c4454402f807200bc00a801d006a009c25f820101f500d601c84f32546013a017c04f007213cc951803909e6007400a8035005e00e42798050806b00e427980351422112c30c850c806b013c1ec803926fa13cc00e85f50ba20b8c02d900924720ef48258055097e03cc96f84ab039e01bc01a40558072013c00e84f30ba20b8c91c904b20120146508850d0072005400e83e525aa184c02783d526fa17d41f480d1098a2a7c32b81d50f9e1c72027c01500062caa017d009004e01b491d401d80aa00bc02785ef0b8e00542cc80510036007404e8b6880a317bc2cc805500a200e4017804b009e17b42e38015098a2da4364849d0016116c10c82010c46060202ac02f0bde00540588b231099014602a804e805f00e402785ef0bda171400a859900a207340ea81d3069a063c0a1850d06ee0dcc1bd823b02263bb4952802f00c201cc100821f04c101860ea81cd010229ea028c04f0bde16643088021069e0b3c16484c3098a030a027c5ef002a01360a88acc8087106430a40398006011400a9216804b1f4c1f340158086005400184b92255005625c80d1097217d40268015004a013a00ad075009a34e422084b900721ff43df92b906ea142c00a808526b62ccc10284cf07ba1834308865725aa0d3c3eb8ea6807300e4026c4b9002e046c219813f0882014429b8061009a41440ba935b22da024c01b406188821bcc804806515061ce2028c13f1f9a1e1c028813f1a72080402682a30ff9014683a844123563cec96a860f0041013609f850b1a720804267804d00062844154806107ba195c1348e7b069d013622c837709720d6c07781650bde095201cc4b90bea009626484a8803f0064058801e804716cc28b8614802f022c1bb80170b8a008c287802d1ce6201c07b4023802e00b404583770bce02542f785c0802f022c1bb837d002e008c00181ed0b3205ac16a85b901c2170402640238056022c1bb837d012e0dd4016806900461ce42668185095e4c540c484db0db2023c1078537005203fc2d9924d0b7213ac28585790b1a0a84070804b060a00b411682651afe00944108761130a246447f89390ed236ba012c08711ee0c3c47c4023804a0cfc19d802d00f201a404d82d50b7203842e0808b06fa005c016837700a201a403c802506760cfc04d803905aa16e4070835106ae025c8d580f90a1e012c2e4808d26261d84011403985aa16e4070833f067611647e085c1168206fc8d580388137030c2c1840b0b610096045802d06ee009406c40699a7201a2028c051014e02d469c86430c81014632385b30b721634292401786ea0ddc01685cb0b9e46e421f80c9088a0d74229850f00d21d4c0288a01023206cc00b408f86ee0dd439c86b501fe4c52045c02b01164144220935b22a61b643df84c9005a046c9518fd50951022e04d808b000610fc2cc816b05aa023c28a85b91d1a038405540a3808e46aa047d0d30117022c19d808f014614542c586430a1a172c07084f708c2) (ReplayFast.packedGroup 6 0x18005100a0002002c0d10006180c24f801080070024002806f096a001400a80810012001c01680590afe00dc01380730006433c36b86d50e321bdc89685ab065e0aec0444003800a002403784b9000e00b402c8081002a15fc0018441202e00dc039805b096e0034275824b1a724664005400d806e009c01a82bd1c8a39c47124007800a000c037800901062502002c009002600240178003006e02040048049001e001c002842b001a005c02880470b6215e406e803a802f10ac040807d006e14ac30387150d8e119400d8db2800b003400c8003006e020400780070a56002480b8017003a00141c5807b006601749a283a100fd00660078003006e0204004805f0716003480b8005002f170c1ed84e1123d001603285930009003e0078002800b00147224015801201bc25c804a80070064011800900ce000c81d801e8007000c00e802100ce01a401e80e90049000e02a8015000e002403484b9004215f401e809f0006005a00ac00900ce00b400a801e804b000c01f4021801201a425c8042802b002400780690972167c10880650b3e002403484b90b2600dc01384b5014201dc722400f82360042004c01500c601840688377001e0074220904b001201b435d808107963b6c19880030099006e086801c802b01b4003807100120184068806300060134074801d09de00940294009808a034403184411a7201840048071009e000c00c80750022014c036829d0042006c00381fb0882133469c808109da141c3728127003a00543418a5f099e195c131401ba0961e2c0858752802f010c02b83310079002600190a50026005c00e8009019e0182004c017003a161400d8009016e17148ee856f002645fc03c85430251002600b801d1a26161400d801305a200248bf80790cc2109c0f8876701760a6473185c701a209348e640178026040400b801300a5005e0108031002e001c00d82d1010207ec00880370a5647fc367867d05ce041401480410bca482c21e845d08c236c4242836b04120172014c215000d00960fd82db0882141c34686e5065a08c4327402185b60b64020401ba21e0204010802b0b0a081c012801b0b8a15bc3b281151bf637b428e8e008043008400c8028804300740188017022a001c03580208063004c0684021810213b428286c50d12006401c876900420cbc942803081071274008401389720032003c007002501ae003806a8103001c062407b800e05fa01fc007007d01de0038a1a80eb001c4ba4073800e0532038c00714dd01be0038b8e80db001c5884069800e2f1a033c00716e9019600381c680c7001c60d4061800e2e6a02fc007182101760038b0c80b7001c4db4059800e2eb202bc0071585015600389c280a7001c4e94051800e277a027c007188101360038ae28097001c5d84047800e304a022c0071889010e0038bf28083001c549403d800e2c2201dc007151900e60038938806b001c4a84033800e271a018c00711fd00a600389188047001c4ae401f800e2fba00ec007002200740068beb0abe2ea200ec0071879006e2c28d130045001e001800680272f74008800d18621b2424e87bf26ba0fa45cf40098bda132406380b6800f004c0038011005a002408d82548013004c05c8007801203440188401003a001c91e87011caa006c0f4831115e62bc45f48aea8037001c00f801323b60ddc0048031080217d400d83110222052c534401b800e007c0098377001200c42008ae1247a1c0472a91db029646fc01440098062004c00f801d000e100400d80b100660ddc00491db0082034c1888873029621c2019c01d006210040038035016217d401980410222291c897895320c100ce1888032806b07a41888abe80672b148e58ac08063004c00f801d0036121401e811d01a200c425a8ab680531974577401f803e006c009804b0402080c2cc800b04a9007e068801d0026006c02582030066007c2e584f50b32172401a8029145e2da201ac01d0026006c02580370802001c019801f0b26142c27a825f0f9e0cbc78a84831d263cac03d84850e2200d408b402983a605e4097902106d22da200fc0130a1a1cac81f8ea9135d0076009801b26fa13cc00f80290096007400384f31f9a1cac01d40338162225200ec201003a002e00580008053007c00d801309e600749be85f50052015c0048377006608041fd80070be64ca2014c00700522b1401ac311148d00a60098007003e13cc20080b1006e00a424284870062219c55a8f2b0982169415787ce80630c443c4802f896a0032014c02f0052395a017c5d50bf21c0472a8311209e2ada014c579034a28e200fc01301a205dc12a401b8036001c07e85d5003e006401484010bf21c0472a8245005e041c39f9061065e0aec3e780fa805f004c01680fa803717d40098037090e029400d80668053004c014817702cd00a600c8070803700bc00f4013808a02a4003801b0062004c2208029096a12743b784bb00b21efc081805c80530114895401380260c440228aba8037004c18880451555004e009804513de176c01b8a750036453c380800714f219c4501401b890e040452684b514b5004e0228037002612142468487008204045268a3d0cea018c33d4013808a265406f82d113de04040098a2b08560422009c00714f210040f487b30e06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31014 : (runProg 6 (evenMask 217) (s31014,get4 s31014 0) p31014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h46 h64 h94 h96 h100 h111 h115 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s31014 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4703 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z894,(R (R (R Z5333 u48 48) u90 90) u93 93),Z894,Z894⟩,⟨(R u7 Z1990 7),(R Z5800 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7566 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4824 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5411 u90 90) u115 115),Z1077,Z1077⟩,⟨(R u111 Z2234 111),Z6759,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3582⟩,⟨⟨(R u65 Z431 65),(R Z5073 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u92 92),(R (R Z5540 u38 38) u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2576,Z6919,Z2576,Z2576⟩,Z3858⟩,⟨⟨(R Z597 u92 92),(R Z5185 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1760 u100 100),(R Z5722 u38 38),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2836,Z7173,Z2836,Z2836⟩,(R (R Z4288 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4761 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R (R Z5362 u90 90) u100 100),Z945,Z945⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5826 u45 45),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3335,Z7672,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z315 7),(R Z4855 u38 38),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5452 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2287,(R Z6804 u116 116),Z2287,Z2287⟩,Z3644⟩,⟨⟨Z503,(R Z5091 u38 38),Z503,Z503⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R (R Z5656 u38 38) u48 48) u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2635,(R Z6980 u116 116),Z2635,Z2635⟩,Z3978⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5214 u45 45) u86 86),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1819,(R (R Z5743 u38 38) u115 115),Z1819,Z1819⟩,⟨Z2884,Z7274,Z2884,Z2884⟩,(R (R Z4384 u42 42) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4780 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z979 28),(R (R Z5378 u42 42) u90 90),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2115 121),(R Z5850 u48 48),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,(R Z7825 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z332 71),Z4874,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1204 u32 32),(R Z5470 u42 42),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u111 Z2434 111),Z6856,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3756⟩,⟨⟨Z543,(R Z5132 u100 100),Z543,Z543⟩,⟨Z1597,(R (R Z5675 u100 100) u115 115),Z1597,Z1597⟩,⟨Z2680,Z7054,Z2680,Z2680⟩,Z4038⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5274 u42 42) u86 86),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1835,(R (R (R Z5761 u42 42) u45 45) u48 48),Z1835,Z1835⟩,⟨(R u57 Z2946 57),Z7378,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4544 u38 38)⟩⟩,⟨⟨⟨Z161,(R Z4798 u90 90),Z161,Z161⟩,⟨(R Z1017 u92 92),(R (R Z5394 u45 45) u90 90),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6716,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3506⟩,⟨⟨(R u71 Z367 71),Z4893,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5491 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2485 111),Z6888,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3801⟩,⟨⟨(R u28 Z565 28),(R Z5158 u48 48),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1698 65),(R Z5703 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7084,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4216 u42 42) u86 86)⟩,⟨⟨(R u65 Z840 65),(R (R Z5313 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R (R Z5779 u42 42) u115 115),Z1919,Z1919⟩,⟨(R u57 Z3031 57),Z7473,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4720,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u86 86),(R (R Z5338 u90 90) u93 93),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u71 Z2010 71),Z5806,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7598,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4842 u48 48) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5415 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2251,Z6764,Z2251,Z2251⟩,Z3589⟩,⟨⟨(R Z464 u42 42),(R (R Z5078 u42 42) u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1392 u92 92),(R (R Z5549 u42 42) u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6927,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z638,(R (R (R Z5196 u86 86) u90 90) u100 100),Z638,Z638⟩,⟨Z1765,(R (R (R Z5727 u38 38) u45 45) u115 115),Z1765,Z1765⟩,⟨Z2855,Z7203,Z2855,Z2855⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u115 115),(R (R (R Z5366 u38 38) u48 48) u90 90),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z2064,(R Z5835 u45 45),Z2064,Z2064⟩,⟨Z3355,Z7777,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4860 u42 42) u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5457 u38 38) u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2293 u100 100),Z6813,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3651⟩,⟨⟨Z518,(R Z5095 u48 48),Z518,Z518⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5661 u38 38) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2668,Z7009,Z2668,Z2668⟩,Z3990⟩,⟨⟨(R u7 Z713 7),(R Z5221 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1823,(R Z5748 u38 38),Z1823,Z1823⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7288 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4785 u90 90) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,(R (R Z5382 u45 45) u90 90),Z983,Z983⟩,⟨(R u121 Z2123 121),(R Z5855 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3443,(R Z7844 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R Z4881 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1213 96),(R Z5476 u115 115),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u111 Z2439 111),Z6863,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3778⟩,⟨⟨Z548,(R Z5137 u100 100),Z548,Z548⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5687 u48 48) u100 100),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2684,Z7061,Z2684,Z2684⟩,(R Z4126 u90 90)⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5285 u45 45) u48 48) u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1839,(R (R Z5767 u42 42) u45 45),Z1839,Z1839⟩,⟨(R u121 Z2957 121),(R Z7393 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4562 u42 42) u48 48)⟩⟩,⟨⟨⟨Z165,Z4804,Z165,Z165⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5398 u48 48) u90 90) u115 115),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2210 u47 47),Z6724,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3534⟩,⟨⟨Z386,(R Z4897 u115 115),Z386,Z386⟩,⟨Z1341,Z5497,Z1341,Z1341⟩,⟨(R (R Z2506 u110 110) u128 128),Z6893,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3809⟩,⟨⟨Z576,(R (R Z5165 u45 45) u48 48),Z576,Z576⟩,⟨(R u65 Z1704 65),(R (R (R Z5709 u38 38) u42 42) u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z7107,Z2758,Z2758⟩,(R Z4240 u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z5318 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R Z5783 u42 42),Z1951,Z1951⟩,⟨(R u121 Z3047 121),Z7489,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4640 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4752 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5354 u90 90) u100 100),Z917,Z917⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5814,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u111 Z3256 111),(R Z7616 u116 116),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4847 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1132 7),(R (R Z5424 u48 48) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2271,(R Z6777 u116 116),Z2271,Z2271⟩,Z3596⟩,⟨⟨(R Z488 u78 78),(R Z5082 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1398 28),(R (R Z5570 u48 48) u93 93),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6934,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3880⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5200 u45 45) u86 86) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1789,(R (R Z5731 u38 38) u45 45),Z1789,Z1789⟩,⟨Z2866,Z7229,Z2866,Z2866⟩,(R Z4332 u42 42)⟩⟩,⟨⟨⟨Z35,(R (R Z4772 u86 86) u100 100),Z35,Z35⟩,⟨Z971,(R (R Z5370 u38 38) u90 90),Z971,Z971⟩,⟨Z2076,(R Z5841 u48 48),Z2076,Z2076⟩,⟨Z3384,Z7798,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z324 71),(R Z4865 u42 42),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5462 u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2336 111),Z6822,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3665⟩,⟨⟨Z525,Z5099,Z525,Z525⟩,⟨Z1566,(R (R Z5666 u42 42) u100 100),Z1566,Z1566⟩,⟨Z2672,(R Z7020 u116 116),Z2672,Z2672⟩,(R Z4012 u42 42)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5258 u38 38) u42 42) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R Z5752 u38 38),Z1827,Z1827⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7298,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4790 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),(R Z5386 u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2131,(R Z5864 u115 115),Z2131,Z2131⟩,Z3471⟩,⟨⟨(R u7 Z343 7),(R Z4885 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1226 96),(R (R Z5483 u45 45) u115 115),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u111 Z2444 111),Z6874,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3784⟩,⟨⟨Z553,(R Z5146 u38 38),Z553,Z553⟩,⟨Z1659,(R (R Z5692 u48 48) u100 100),Z1659,Z1659⟩,⟨Z2688,Z7069,Z2688,Z2688⟩,Z4168⟩,⟨⟨Z802,(R (R Z5295 u48 48) u86 86),Z802,Z802⟩,⟨Z1898,(R (R Z5771 u42 42) u48 48),Z1898,Z1898⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7439,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4576 u42 42)⟩⟩,⟨⟨⟨Z188,(R Z4808 u115 115),Z188,Z188⟩,⟨Z1044,(R (R Z5402 u48 48) u90 90),Z1044,Z1044⟩,⟨(R u111 Z2220 111),Z6733,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3548⟩,⟨⟨(R u65 Z415 65),Z4901,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5503,Z1358,Z1358⟩,⟨(R u57 Z2518 57),Z6897,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3825⟩,⟨⟨Z583,(R Z5174 u48 48),Z583,Z583⟩,⟨Z1743,(R (R Z5713 u38 38) u42 42),Z1743,Z1743⟩,⟨(R (R Z2767 u118 118) u125 125),Z7124,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5322 u90 90) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1973 u118 118),(R Z5787 u42 42),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3060 121),(R Z7510 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4655 u48 48) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4757 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R (R Z5358 u90 90) u100 100) u115 115),Z941,Z941⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5820 u45 45) u48 48),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3322,Z7642,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4851 u38 38) u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5446 u45 45) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2278,(R Z6791 u116 116),Z2278,Z2278⟩,Z3613⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5086 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u28 Z1408 28),(R Z5586 u93 93),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2620,Z6942,Z2620,Z2620⟩,Z3884⟩,⟨⟨(R u14 Z657 14),(R (R Z5205 u86 86) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5735 u38 38) u48 48),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2875,Z7267,Z2875,Z2875⟩,(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4776 u45 45) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z975 28),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2081 u100 100),(R (R Z5846 u48 48) u115 115),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3390,(R Z7810 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z328 71),(R Z4869 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R (R Z5466 u42 42) u48 48),Z1177,Z1177⟩,⟨(R u111 Z2430 111),(R Z6837 u116 116),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3691⟩,⟨⟨Z535,(R Z5113 u93 93),Z535,Z535⟩,⟨(R u96 Z1585 96),(R (R Z5670 u42 42) u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2676,Z7037,Z2676,Z2676⟩,(R Z4022 u48 48)⟩,⟨⟨(R u71 Z742 71),(R (R Z5268 u42 42) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R Z5757 u42 42),Z1831,Z1831⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7341 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R (R Z4516 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4794 u90 90) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z997,(R (R (R Z5390 u45 45) u48 48) u90 90),Z997,Z997⟩,⟨Z2177,Z5871,Z2177,Z2177⟩,Z3500⟩,⟨⟨(R u71 Z363 71),(R Z4889 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R Z5487 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2450 111),Z6884,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3793⟩,⟨⟨(R u28 Z558 28),(R Z5151 u42 42),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1689 65),(R (R Z5698 u100 100) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2692,Z7077,Z2692,Z2692⟩,Z4184⟩,⟨⟨Z811,(R (R Z5305 u86 86) u115 115),Z811,Z811⟩,⟨Z1903,(R Z5775 u42 42),Z1903,Z1903⟩,⟨(R u57 Z3021 57),(R Z7466 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4592 u45 45)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4812,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5407 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u111 Z2226 111),(R Z6746 u116 116),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),(R Z5058 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5508,Z1384,Z1384⟩,⟨(R u121 Z2550 121),Z6903,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3829⟩,⟨⟨(R Z593 u92 92),(R Z5178 u115 115),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1756,(R (R Z5717 u38 38) u45 45),Z1756,Z1756⟩,⟨Z2825,(R Z7165 u116 116),Z2825,Z2825⟩,(R (R Z4276 u42 42) u90 90)⟩,⟨⟨Z879,(R (R (R Z5328 u90 90) u93 93) u100 100),Z879,Z879⟩,⟨Z1977,(R (R Z5791 u45 45) u115 115),Z1977,Z1977⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7537 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4676 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4704 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R (R Z5334 u90 90) u93 93),Z906,Z906⟩,⟨(R u7 Z1993 7),(R Z5801 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7569,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4838 u38 38) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5412 u90 90),Z1079,Z1079⟩,⟨Z2239,Z6760,Z2239,Z2239⟩,Z3583⟩,⟨⟨Z436,(R (R Z5074 u90 90) u93 93),Z436,Z436⟩,⟨(R Z1389 u92 92),(R (R Z5542 u42 42) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6920,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R Z598 u92 92),(R Z5186 u115 115),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1761 u100 100),(R Z5723 u38 38),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2848,Z7195,Z2848,Z2848⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,(R (R (R Z5363 u38 38) u42 42) u90 90),Z948,Z948⟩,⟨(R Z2055 u48 48),(R (R Z5830 u45 45) u115 115),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3341,(R Z7687 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z316 7),(R Z4857 u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5454 u38 38) u42 42),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2289 u100 100),Z6806,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3645⟩,⟨⟨Z514,(R Z5092 u42 42),Z514,Z514⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R (R Z5658 u38 38) u100 100) u115 115),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2637,Z6981,Z2637,Z2637⟩,Z3980⟩,⟨⟨Z705,(R (R Z5215 u48 48) u86 86),Z705,Z705⟩,⟨Z1820,(R (R Z5744 u38 38) u115 115),Z1820,Z1820⟩,⟨Z2885,(R Z7276 u116 116),Z2885,Z2885⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4782 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,(R (R Z5379 u42 42) u90 90),Z980,Z980⟩,⟨(R u121 Z2117 121),(R Z5851 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z7828 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z333 71),Z4875,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1205,(R Z5471 u42 42),Z1205,Z1205⟩,⟨(R u111 Z2435 111),Z6858,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3763⟩,⟨⟨Z544,(R (R Z5133 u100 100) u115 115),Z544,Z544⟩,⟨Z1598,(R Z5677 u100 100),Z1598,Z1598⟩,⟨Z2681,Z7055,Z2681,Z2681⟩,Z4042⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5275 u42 42) u86 86),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1836,(R (R Z5762 u42 42) u45 45),Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7381 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4548 u38 38)⟩⟩,⟨⟨⟨Z162,(R Z4801 u100 100),Z162,Z162⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5395 u45 45) u90 90),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6717,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R u71 Z368 71),(R Z4894 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5492 u48 48),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u111 Z2487 111),Z6889,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3803⟩,⟨⟨(R u28 Z566 28),Z5162,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1700 65),(R Z5704 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7086,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4232 u86 86)⟩,⟨⟨(R u65 Z843 65),(R (R Z5315 u90 90) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,(R (R Z5780 u42 42) u115 115),Z1920,Z1920⟩,⟨(R u57 Z3032 57),(R Z7481 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4624 u45 45) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4724,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u90 90),(R (R Z5339 u90 90) u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5809 u115 115),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7603 u116 116),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4843 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5416 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2252,Z6767,Z2252,Z2252⟩,Z3591⟩,⟨⟨Z470,(R Z5079 u90 90),Z470,Z470⟩,⟨Z1393,(R (R Z5550 u42 42) u93 93),Z1393,Z1393⟩,⟨Z2596,Z6928,Z2596,Z2596⟩,Z3866⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5197 u38 38) u86 86) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1773,(R (R Z5728 u38 38) u45 45),Z1773,Z1773⟩,⟨Z2859,Z7204,Z2859,Z2859⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4766,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u115 115),(R (R Z5367 u38 38) u90 90),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z2070,(R Z5837 u45 45),Z2070,Z2070⟩,⟨Z3357,(R Z7780 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4861 u42 42) u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5458 u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2294 u100 100),(R Z6816 u116 116),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3658⟩,⟨⟨Z519,Z5096,Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5663 u42 42) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2669,Z7011,Z2669,Z2669⟩,(R Z4002 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5248 u42 42) u86 86) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R Z5749 u38 38),Z1824,Z1824⟩,⟨(R (R Z2900 u54 54) u64 64),Z7293,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4484 u45 45) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4787 u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z984 28),(R (R Z5383 u48 48) u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2125 121),Z5858,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3446,(R Z7848 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z340 7),(R Z4882 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1215,Z5479,Z1215,Z1215⟩,⟨(R u111 Z2440 111),Z6864,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3780⟩,⟨⟨(R u28 Z549 28),(R (R Z5138 u38 38) u42 42),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1640 96),(R (R (R Z5688 u48 48) u100 100) u115 115),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2685,Z7063,Z2685,Z2685⟩,(R Z4128 u90 90)⟩,⟨⟨Z791,(R (R Z5290 u45 45) u86 86),Z791,Z791⟩,⟨Z1871,(R (R Z5768 u42 42) u48 48),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z7397 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4564 u42 42) u48 48)⟩⟩,⟨⟨⟨Z166,(R Z4805 u45 45),Z166,Z166⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5399 u48 48) u90 90),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2212 u47 47),(R Z6729 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3545⟩,⟨⟨Z387,Z4898,Z387,Z387⟩,⟨(R u28 Z1346 28),(R Z5499 u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,Z3818⟩,⟨⟨Z577,(R Z5170 u45 45),Z577,Z577⟩,⟨Z1712,(R (R (R Z5710 u38 38) u42 42) u48 48),Z1712,Z1712⟩,⟨Z2761,Z7111,Z2761,Z2761⟩,(R Z4244 u86 86)⟩,⟨⟨(R u65 Z851 65),(R (R Z5319 u45 45) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z5784 u42 42),Z1954,Z1954⟩,⟨(R u121 Z3048 121),Z7490,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4644 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R (R Z5355 u45 45) u90 90) u100 100),Z926,Z926⟩,⟨(R u71 Z2019 71),Z5816,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u111 Z3257 111),(R Z7632 u116 116),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4848 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5429 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2272,Z6786,Z2272,Z2272⟩,Z3606⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5083 u90 90) u115 115),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 Z1402 28),(R (R Z5571 u48 48) u93 93),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6937,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3881⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5201 u48 48) u86 86) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1790,(R (R Z5732 u38 38) u48 48),Z1790,Z1790⟩,⟨(R Z2872 u115 115),(R Z7263 u116 116),(R Z2872 u115 115),(R Z2872 u115 115)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4773 u38 38) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z972 28),(R (R Z5371 u38 38) u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2077 u100 100),(R Z5842 u48 48),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3385,Z7799,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z325 71),(R Z4866 u42 42),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5463 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3670⟩,⟨⟨Z526,Z5100,Z526,Z526⟩,⟨(R Z1574 u32 32),(R (R (R Z5667 u42 42) u100 100) u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2673,Z7021,Z2673,Z2673⟩,Z4014⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5260 u38 38) u45 45) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,(R (R Z5753 u42 42) u45 45),Z1828,Z1828⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7300,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R (R Z4495 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4791 u45 45) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z988 28),(R Z5387 u90 90),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2164,(R Z5866 u115 115),Z2164,Z2164⟩,Z3472⟩,⟨⟨(R u7 Z344 7),(R Z4886 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1227,(R Z5484 u45 45),Z1227,Z1227⟩,⟨(R u111 Z2446 111),(R Z6876 u116 116),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3786⟩,⟨⟨(R u28 Z554 28),(R Z5148 u42 42),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1663 1),(R (R Z5693 u100 100) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2689,Z7070,Z2689,Z2689⟩,Z4177⟩,⟨⟨(R u96 Z803 96),(R (R Z5296 u48 48) u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1899,(R (R Z5772 u42 42) u48 48),Z1899,Z1899⟩,⟨Z3018,Z7443,Z3018,Z3018⟩,(R Z4580 u42 42)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4809,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R (R Z5403 u90 90) u115 115),Z1046,Z1046⟩,⟨(R u111 Z2221 111),Z6740,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3550⟩,⟨⟨(R u65 Z418 65),Z4902,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5505,Z1378,Z1378⟩,⟨(R u121 Z2538 121),(R Z6899 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3826⟩,⟨⟨Z585,(R Z5175 u48 48),Z585,Z585⟩,⟨Z1744,(R (R Z5714 u38 38) u42 42),Z1744,Z1744⟩,⟨(R (R Z2769 u118 118) u125 125),Z7153,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z864,(R Z5324 u90 90),Z864,Z864⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5788 u42 42),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z3069 u115 115),Z7511,(R Z3069 u115 115),(R Z3069 u115 115)⟩,(R Z4666 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4758 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,(R (R Z5359 u90 90) u100 100),Z942,Z942⟩,⟨Z2030,(R (R Z5821 u45 45) u48 48),Z2030,Z2030⟩,⟨Z3326,Z7659,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4852 u38 38) u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5447 u48 48) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,Z6793,Z2280,Z2280⟩,Z3620⟩,⟨⟨Z493,(R Z5087 u90 90),Z493,Z493⟩,⟨(R u28 Z1409 28),(R (R (R Z5653 u38 38) u42 42) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2623,Z6955,Z2623,Z2623⟩,Z3886⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z5206 u86 86) u90 90),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5736 u38 38) u48 48),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R Z2876 u115 115),Z7268,(R Z2876 u115 115),(R Z2876 u115 115)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4777 u48 48) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R (R (R Z5375 u42 42) u48 48) u90 90),Z976,Z976⟩,⟨(R Z2082 u100 100),(R Z5847 u48 48),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3413,(R Z7813 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z329 71),Z4870,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5467 u42 42),Z1182,Z1182⟩,⟨(R u111 Z2431 111),Z6849,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3694⟩,⟨⟨Z538,(R (R Z5127 u38 38) u100 100),Z538,Z538⟩,⟨(R u96 Z1586 96),(R (R Z5671 u42 42) u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2677,Z7038,Z2677,Z2677⟩,Z4028⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5269 u42 42) u45 45) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,(R Z5758 u42 42),Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z7370,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4524 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4795 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,(R (R Z5391 u45 45) u90 90),Z999,Z999⟩,⟨(R (R Z2183 u110 110) u122 122),Z5872,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3501⟩,⟨⟨(R u71 Z364 71),Z4890,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5488 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2451 111),Z6885,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3795⟩,⟨⟨(R u28 Z560 28),(R (R Z5152 u42 42) u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1692 65),(R (R Z5699 u100 100) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,Z7078,Z2719,Z2719⟩,(R (R Z4192 u86 86) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5308 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,(R Z5776 u42 42),Z1905,Z1905⟩,⟨(R u57 Z3022 57),Z7469,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4594 u48 48)⟩⟩,⟨⟨⟨Z194,(R (R Z4815 u38 38) u93 93),Z194,Z194⟩,⟨(R Z1072 u86 86),(R (R Z5408 u90 90) u115 115),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u111 Z2228 111),Z6749,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3568⟩,⟨⟨(R u65 Z427 65),(R (R Z5063 u42 42) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R (R (R Z5522 u42 42) u93 93) u100 100),Z1385,Z1385⟩,⟨(R u121 Z2551 121),Z6905,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨Z594,Z5180,Z594,Z594⟩,⟨Z1757,(R (R Z5718 u38 38) u48 48),Z1757,Z1757⟩,⟨Z2826,(R Z7168 u116 116),Z2826,Z2826⟩,(R Z4278 u90 90)⟩,⟨⟨Z882,(R (R (R Z5329 u38 38) u90 90) u93 93),Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z5796 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7550 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4707 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5335 u90 90) u93 93) u115 115),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1996 7),Z5803,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3211,Z7577,Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4839 u42 42) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5413 u90 90),Z1082,Z1082⟩,⟨Z2242,(R Z6762 u116 116),Z2242,Z2242⟩,Z3585⟩,⟨⟨Z440,(R (R Z5076 u90 90) u100 100),Z440,Z440⟩,⟨(R Z1390 u92 92),(R (R (R Z5544 u42 42) u48 48) u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6923,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3860⟩,⟨⟨Z599,Z5188,Z599,Z599⟩,⟨(R Z1762 u100 100),(R (R (R Z5725 u38 38) u45 45) u48 48),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2853,Z7198,Z2853,Z2853⟩,(R (R Z4295 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4763 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,(R (R Z5364 u38 38) u90 90),Z964,Z964⟩,⟨Z2058,(R (R Z5831 u45 45) u115 115),Z2058,Z2058⟩,⟨Z3351,(R Z7716 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),(R Z4858 u38 38),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5455 u38 38),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2290 u100 100),Z6807,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3647⟩,⟨⟨Z515,Z5093,Z515,Z515⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5659 u38 38) u100 100),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2638,Z6988,Z2638,Z2638⟩,(R Z3986 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5218 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,(R (R Z5745 u38 38) u115 115),Z1821,Z1821⟩,⟨Z2888,Z7283,Z2888,Z2888⟩,(R (R Z4474 u42 42) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4783 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z981 28),(R (R Z5380 u42 42) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2119 121),(R Z5852 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z7832 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z334,(R (R Z4876 u45 45) u48 48),Z334,Z334⟩,⟨(R Z1207 u32 32),(R Z5472 u42 42),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2437 111),Z6859,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3775⟩,⟨⟨Z545,(R Z5135 u100 100),Z545,Z545⟩,⟨(R Z1605 u93 93),(R (R (R Z5680 u45 45) u48 48) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2682,Z7056,Z2682,Z2682⟩,Z4044⟩,⟨⟨Z758,(R (R Z5276 u42 42) u86 86),Z758,Z758⟩,⟨Z1837,(R (R Z5765 u42 42) u45 45),Z1837,Z1837⟩,⟨(R u121 Z2955 121),Z7382,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4554 u42 42)⟩⟩,⟨⟨⟨Z163,(R Z4802 u38 38),Z163,Z163⟩,⟨(R Z1019 u116 116),(R (R Z5396 u45 45) u90 90),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2189,Z6719,Z2189,Z2189⟩,Z3528⟩,⟨⟨(R u71 Z369 71),(R Z4895 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1302 28),(R Z5493 u48 48),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u111 Z2489 111),Z6890,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3805⟩,⟨⟨Z573,Z5163,Z573,Z573⟩,⟨(R u65 Z1701 65),(R Z5705 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7088,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4235 u86 86) u115 115)⟩,⟨⟨(R u65 Z845 65),(R (R Z5316 u38 38) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,(R (R Z5781 u42 42) u115 115),Z1921,Z1921⟩,⟨(R u57 Z3033 57),Z7482,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4631 u45 45) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5352 u38 38) u90 90) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5810 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u111 Z3254 111),Z7604,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z247,(R (R Z4844 u100 100) u115 115),Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5417 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2262,Z6772,Z2262,Z2262⟩,Z3593⟩,⟨⟨Z481,(R (R Z5080 u45 45) u90 90),Z481,Z481⟩,⟨(R u28 Z1396 28),(R Z5557 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6932,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3868⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5198 u42 42) u86 86) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1787,(R (R Z5729 u38 38) u45 45),Z1787,Z1787⟩,⟨Z2860,(R Z7225 u116 116),Z2860,Z2860⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4767,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5368 u38 38) u90 90) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2071,(R (R Z5838 u48 48) u115 115),Z2071,Z2071⟩,⟨Z3359,(R Z7789 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z321 71),(R Z4862 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5459 u38 38) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2332 111),Z6818,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3661⟩,⟨⟨Z522,(R Z5097 u115 115),Z522,Z522⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5664 u42 42) u45 45) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2670,(R Z7014 u116 116),Z2670,Z2670⟩,(R Z4004 u100 100)⟩,⟨⟨(R u7 Z719 7),(R (R Z5249 u86 86) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z5750 u38 38),Z1825,Z1825⟩,⟨(R (R Z2904 u54 54) u64 64),Z7294,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4488 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4788 u38 38) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z985 28),(R Z5384 u90 90),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2126 121),Z5860,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447⟩,⟨⟨(R u7 Z341 7),(R Z4883 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1217 96),(R (R Z5481 u45 45) u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u111 Z2441 111),Z6865,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3782⟩,⟨⟨Z551,(R (R Z5141 u38 38) u48 48),Z551,Z551⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5690 u48 48) u100 100),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2686,Z7064,Z2686,Z2686⟩,Z4130⟩,⟨⟨(R u96 Z794 96),(R (R Z5292 u48 48) u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5769 u42 42) u48 48) u115 115),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2962 121),(R Z7409 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4571 u42 42) u115 115)⟩⟩,⟨⟨⟨Z181,(R Z4806 u48 48),Z181,Z181⟩,⟨Z1023,(R (R Z5400 u48 48) u90 90),Z1023,Z1023⟩,⟨(R u111 Z2216 111),Z6731,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3546⟩,⟨⟨(R u1 Z389 1),Z4899,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1347 28),(R Z5501 u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z579,(R Z5172 u48 48),Z579,Z579⟩,⟨(R Z1735 u38 38),(R (R Z5711 u38 38) u42 42),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,Z7114,Z2764,Z2764⟩,(R Z4248 u86 86)⟩,⟨⟨(R u65 Z853 65),(R (R Z5320 u48 48) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,(R Z5785 u42 42),Z1957,Z1957⟩,⟨(R u121 Z3056 121),(R Z7499 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4648 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4754 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R (R Z5356 u48 48) u90 90) u100 100),Z938,Z938⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5817 u45 45) u48 48),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7639,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4849 u38 38) u42 42),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1137 7),(R (R Z5443 u38 38) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2274,Z6788,Z2274,Z2274⟩,Z3609⟩,⟨⟨(R Z490 u90 90),(R Z5084 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 Z1403 28),(R (R Z5579 u93 93) u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6939,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3882⟩,⟨⟨(R u14 Z654 14),(R (R Z5202 u86 86) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1791,(R (R (R Z5733 u38 38) u48 48) u115 115),Z1791,Z1791⟩,⟨(R Z2873 u115 115),Z7264,(R Z2873 u115 115),(R Z2873 u115 115)⟩,(R Z4340 u45 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4774 u42 42) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5372 u38 38) u90 90),Z973,Z973⟩,⟨(R Z2078 u100 100),(R (R Z5844 u48 48) u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3386,(R Z7801 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z326 71),(R Z4867 u42 42),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5464 u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 Z2428 111),(R Z6827 u116 116),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3689⟩,⟨⟨Z529,Z5101,Z529,Z529⟩,⟨(R Z1578 u32 32),(R (R Z5668 u42 42) u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2674,(R Z7029 u116 116),Z2674,Z2674⟩,Z4016⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5261 u38 38) u48 48) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,(R (R Z5754 u42 42) u48 48),Z1829,Z1829⟩,⟨(R (R Z2927 u116 116) u118 118),Z7302,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4792 u48 48) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5388 u90 90),Z989,Z989⟩,⟨Z2166,(R Z5868 u115 115),Z2166,Z2166⟩,Z3489⟩,⟨⟨(R u71 Z361 71),(R Z4887 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1228 96),(R Z5485 u45 45),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u111 Z2448 111),(R Z6879 u116 116),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3787⟩,⟨⟨Z555,(R (R Z5149 u42 42) u45 45),Z555,Z555⟩,⟨(R u1 Z1666 1),(R Z5695 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2690,Z7073,Z2690,Z2690⟩,Z4179⟩,⟨⟨(R u96 Z804 96),(R (R Z5297 u48 48) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1900,(R (R Z5773 u42 42) u48 48),Z1900,Z1900⟩,⟨(R u57 Z3019 57),Z7461,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4584 u42 42)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4810,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R Z5405 u90 90),Z1049,Z1049⟩,⟨(R u111 Z2222 111),Z6741,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3551⟩,⟨⟨(R u65 Z421 65),Z4903,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z5506,Z1379,Z1379⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3827⟩,⟨⟨Z587,(R Z5176 u48 48),Z587,Z587⟩,⟨Z1746,(R (R Z5715 u38 38) u42 42),Z1746,Z1746⟩,⟨(R (R Z2770 u118 118) u125 125),Z7154,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨Z875,(R Z5325 u90 90),Z875,Z875⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5789 u45 45) u48 48),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3071,Z7518,Z3071,Z3071⟩,(R Z4668 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5360 u90 90) u100 100),Z943,Z943⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5822 u45 45) u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3328,Z7666,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z306 7),(R Z4853 u38 38),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5448 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2281,Z6794,Z2281,Z2281⟩,Z3633⟩,⟨⟨Z499,(R Z5088 u93 93),Z499,Z499⟩,⟨(R u28 Z1410 28),(R (R Z5654 u38 38) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2632,(R Z6957 u116 116),Z2632,Z2632⟩,(R Z3927 u100 100)⟩,⟨⟨(R u14 Z663 14),(R (R Z5207 u86 86) u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5737 u38 38) u48 48),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R Z2877 u115 115),(R Z7270 u116 116),(R Z2877 u115 115),(R Z2877 u115 115)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4778 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z977,(R (R Z5376 u42 42) u90 90),Z977,Z977⟩,⟨Z2083,(R Z5848 u48 48),Z2083,Z2083⟩,⟨Z3422,(R Z7817 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z330 71),Z4872,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,(R (R Z5468 u42 42) u115 115),Z1195,Z1195⟩,⟨(R u111 Z2432 111),Z6851,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3696⟩,⟨⟨Z540,(R (R Z5128 u42 42) u100 100),Z540,Z540⟩,⟨(R u96 Z1588 96),(R (R Z5673 u48 48) u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2678,Z7046,Z2678,Z2678⟩,(R Z4030 u115 115)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z5270 u42 42) u48 48) u86 86),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1833,(R Z5759 u42 42),Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z7372,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4528 u38 38) u48 48)⟩⟩,⟨⟨⟨Z141,(R Z4796 u90 90),Z141,Z141⟩,⟨Z1002,(R (R (R Z5392 u45 45) u90 90) u115 115),Z1002,Z1002⟩,⟨(R (R Z2185 u110 110) u122 122),Z6713,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3503⟩,⟨⟨(R u71 Z365 71),Z4891,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z5489 u48 48) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2452 111),Z6886,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3799⟩,⟨⟨(R u28 Z563 28),(R Z5155 u42 42),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1694 65),(R (R Z5700 u100 100) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z7080 u116 116),Z2735,Z2735⟩,(R Z4196 u86 86)⟩,⟨⟨(R u1 Z817 1),(R Z5310 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,(R Z5777 u42 42),Z1911,Z1911⟩,⟨(R u57 Z3029 57),Z7470,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4600⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4816 u42 42) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5409 u90 90) u115 115),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u111 Z2232 111),Z6751,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R (R Z5066 u48 48) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R (R Z5530 u93 93) u100 100),Z1386,Z1386⟩,⟨(R Z2556 u115 115),Z6906,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3833⟩,⟨⟨(R Z595 u92 92),Z5181,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1758,(R (R Z5720 u38 38) u115 115),Z1758,Z1758⟩,⟨Z2827,Z7169,Z2827,Z2827⟩,(R (R Z4284 u45 45) u90 90)⟩,⟨⟨Z887,(R (R (R Z5330 u42 42) u90 90) u93 93),Z887,Z887⟩,⟨(R u7 Z1984 7),(R (R Z5797 u48 48) u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z7559 u116 116),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,(R Z4695 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5337 u90 90) u93 93),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u71 Z2007 71),Z5805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7586 u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4841 u45 45) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5414 u90 90),Z1088,Z1088⟩,⟨Z2250,Z6763,Z2250,Z2250⟩,Z3586⟩,⟨⟨(R u14 Z452 14),(R (R Z5077 u38 38) u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1391 u92 92),(R (R Z5547 u42 42) u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6925,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R Z625 u45 45),Z5190,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1764 u100 100),(R (R Z5726 u38 38) u45 45),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2854,(R Z7200 u116 116),Z2854,Z2854⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u115 115),(R (R (R Z5365 u38 38) u45 45) u90 90),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2059,(R Z5833 u45 45),Z2059,Z2059⟩,⟨Z3353,(R Z7732 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),(R Z4859 u42 42),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5456 u38 38) u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2292 u100 100),Z6811,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3649⟩,⟨⟨Z517,(R Z5094 u45 45),Z517,Z517⟩,⟨Z1461,(R (R Z5660 u38 38) u100 100),Z1461,Z1461⟩,⟨Z2667,(R Z6990 u116 116),Z2667,Z2667⟩,(R Z3988 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5219 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R Z5747 u38 38),Z1822,Z1822⟩,⟨Z2897,(R Z7285 u116 116),Z2897,Z2897⟩,(R (R Z4476 u42 42) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4784 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5381 u42 42) u90 90),Z982,Z982⟩,⟨(R u121 Z2121 121),(R Z5854 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3430,(R Z7842 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z337 7),(R Z4877 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1208 u32 32),(R Z5474 u48 48),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2438 111),(R Z6861 u116 116),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3776⟩,⟨⟨Z546,(R Z5136 u100 100),Z546,Z546⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5685 u45 45) u100 100),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2683,Z7059,Z2683,Z2683⟩,Z4046⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5283 u86 86),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1838,(R (R Z5766 u42 42) u45 45),Z1838,Z1838⟩,⟨(R u121 Z2956 121),(R Z7390 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4560 u42 42) u45 45)⟩⟩,⟨⟨⟨Z164,(R Z4803 u42 42),Z164,Z164⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5397 u48 48) u90 90),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,Z3530⟩,⟨⟨(R u71 Z370 71),(R Z4896 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5494 u115 115),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2498,Z6892,Z2498,Z2498⟩,Z3806⟩,⟨⟨Z574,Z5164,Z574,Z574⟩,⟨(R u65 Z1703 65),(R Z5707 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,(R Z7093 u116 116),Z2757,Z2757⟩,(R (R Z4236 u86 86) u115 115)⟩,⟨⟨(R u65 Z847 65),(R (R Z5317 u42 42) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,(R (R Z5782 u42 42) u115 115),Z1923,Z1923⟩,⟨(R u121 Z3045 121),(R Z7484 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4636 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4751 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5353 u42 42) u90 90) u100 100),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u71 Z2016 71),Z5812,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3255,Z7613,Z3255,Z3255⟩⟩,⟨⟨Z286,(R Z4846 u100 100),Z286,Z286⟩,⟨Z1129,(R (R Z5420 u38 38) u93 93),Z1129,Z1129⟩,⟨Z2269,Z6774,Z2269,Z2269⟩,Z3594⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5081 u48 48) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1397 28),(R (R Z5564 u45 45) u93 93),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6933,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3875⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5199 u86 86) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1788,(R (R Z5730 u38 38) u45 45),Z1788,Z1788⟩,⟨Z2865,Z7227,Z2865,Z2865⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4768 u86 86) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R Z5369 u38 38) u90 90),Z970,Z970⟩,⟨Z2072,(R Z5840 u48 48),Z2072,Z2072⟩,⟨Z3382,(R Z7796 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4863 u42 42) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5461 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2334 111),Z6820,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3663⟩,⟨⟨Z523,Z5098,Z523,Z523⟩,⟨Z1553,(R (R (R Z5665 u42 42) u48 48) u100 100),Z1553,Z1553⟩,⟨Z2671,Z7017,Z2671,Z2671⟩,(R Z4010 u42 42)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5253 u86 86) u100 100) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R Z5751 u38 38),Z1826,Z1826⟩,⟨Z2914,Z7295,Z2914,Z2914⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4789 u42 42) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R (R Z5385 u90 90) u115 115),Z986,Z986⟩,⟨(R u121 Z2128 121),Z5862,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨(R u7 Z342 7),(R (R Z4884 u48 48) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1225 96),(R Z5482 u45 45),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u111 Z2443 111),(R Z6867 u116 116),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3783⟩,⟨⟨(R u28 Z552 28),(R (R Z5143 u38 38) u115 115),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5691 u48 48) u100 100),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2687,Z7068,Z2687,Z2687⟩,(R Z4164 u48 48)⟩,⟨⟨(R u96 Z801 96),(R (R Z5294 u48 48) u86 86),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1897 u45 45),(R (R Z5770 u42 42) u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2963 121),Z7433,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4572 u42 42) u115 115)⟩⟩,⟨⟨⟨Z184,Z4807,Z184,Z184⟩,⟨Z1032,(R (R Z5401 u48 48) u90 90),Z1032,Z1032⟩,⟨Z2219,Z6732,Z2219,Z2219⟩,Z3547⟩,⟨⟨(R u1 Z398 1),Z4900,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),(R Z5502 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u57 Z2512 57),Z6896,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨Z581,(R (R Z5173 u48 48) u115 115),Z581,Z581⟩,⟨(R Z1736 u42 42),(R (R (R Z5712 u38 38) u42 42) u115 115),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7121,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4252 u86 86)⟩,⟨⟨(R u65 Z854 65),(R Z5321 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5786 u42 42),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z3057 121),Z7508,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4652 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4756 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R Z5357 u90 90) u100 100),Z940,Z940⟩,⟨(R u71 Z2022 71),(R (R (R Z5818 u45 45) u48 48) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7641 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4850 u38 38),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),(R (R Z5444 u42 42) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2275,Z6789,Z2275,Z2275⟩,Z3611⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5085 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 Z1404 28),(R Z5584 u93 93),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2619,Z6941,Z2619,Z2619⟩,Z3883⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R (R Z5203 u86 86) u90 90) u115 115),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R Z1813 u100 100),(R (R Z5734 u38 38) u48 48),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2874 u115 115),Z7265,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4775 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,(R (R Z5373 u42 42) u90 90),Z974,Z974⟩,⟨(R Z2079 u100 100),(R (R Z5845 u48 48) u115 115),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3388,Z7808,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z327 71),(R Z4868 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5465 u42 42) u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2429 111),Z6828,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3690⟩,⟨⟨Z531,(R (R Z5108 u48 48) u93 93),Z531,Z531⟩,⟨(R u96 Z1584 96),(R (R Z5669 u42 42) u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2675,(R Z7032 u116 116),Z2675,Z2675⟩,(R Z4020 u45 45)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5266 u38 38) u86 86),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1830,(R Z5755 u42 42),Z1830,Z1830⟩,⟨(R (R Z2928 u118 118) u128 128),Z7303,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4793 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z990 28),(R Z5389 u90 90),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2171,Z5869,Z2171,Z2171⟩,Z3498⟩,⟨⟨(R u71 Z362 71),(R Z4888 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u86 86),(R Z5486 u45 45),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u111 Z2449 111),(R Z6883 u116 116),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3789⟩,⟨⟨(R u28 Z556 28),(R (R Z5150 u42 42) u48 48),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1672 1),(R Z5696 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2691,Z7075,Z2691,Z2691⟩,Z4182⟩,⟨⟨(R Z806 u78 78),(R Z5301 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1902,(R (R Z5774 u42 42) u115 115),Z1902,Z1902⟩,⟨(R u57 Z3020 57),Z7463,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4588 u42 42)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4811,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1062,(R Z5406 u90 90),Z1062,Z1062⟩,⟨Z2224,Z6743,Z2224,Z2224⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R (R Z5057 u86 86) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5507,Z1381,Z1381⟩,⟨(R u121 Z2542 121),Z6901,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3828⟩,⟨⟨Z590,(R Z5177 u48 48),Z590,Z590⟩,⟨Z1755,(R (R Z5716 u38 38) u42 42),Z1755,Z1755⟩,⟨(R Z2771 u125 125),(R Z7156 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4274 u42 42) u90 90)⟩,⟨⟨Z877,(R Z5326 u90 90),Z877,Z877⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5790 u45 45),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u28 Z3091 28),(R Z7520 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4675 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4760 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,(R (R Z5361 u90 90) u100 100),Z944,Z944⟩,⟨(R Z2053 u38 38),(R Z5825 u45 45),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3333,(R Z7671 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4854 u38 38) u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5449 u100 100) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2284,Z6795,Z2284,Z2284⟩,Z3642⟩,⟨⟨Z500,(R Z5090 u100 100),Z500,Z500⟩,⟨(R u28 Z1414 28),(R (R (R Z5655 u38 38) u45 45) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2634,Z6978,Z2634,Z2634⟩,Z3966⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5212 u42 42) u86 86),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R Z1817 u115 115),(R Z5741 u38 38),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2878,Z7273,Z2878,Z2878⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4779 u86 86) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),(R (R (R Z5377 u42 42) u90 90) u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2112 121),(R Z5849 u48 48),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3424,Z7823,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z331 71),Z4873,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u32 32),(R Z5469 u42 42),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2433 111),(R Z6854 u116 116),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3716⟩,⟨⟨Z541,(R (R Z5131 u48 48) u100 100),Z541,Z541⟩,⟨(R u96 Z1589 96),(R Z5674 u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2679,Z7048,Z2679,Z2679⟩,(R Z4031 u115 115)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5272 u42 42) u86 86) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z5760 u42 42),Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R Z7375 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4535 u38 38) u115 115)⟩⟩,⟨⟨⟨Z156,(R Z4797 u90 90),Z156,Z156⟩,⟨Z1008,(R (R Z5393 u45 45) u90 90),Z1008,Z1008⟩,⟨(R Z2186 u122 122),Z6715,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3505⟩,⟨⟨(R u71 Z366 71),Z4892,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5490 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2453 111),Z6887,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3800⟩,⟨⟨Z564,(R Z5156 u42 42),Z564,Z564⟩,⟨(R u65 Z1695 65),(R (R Z5701 u100 100) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7083,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4212 u38 38) u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z5312 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,(R Z5778 u42 42),Z1914,Z1914⟩,⟨(R u57 Z3030 57),(R Z7472 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4603 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4819 u48 48) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5410 u90 90) u115 115),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u111 Z2233 111),Z6757,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3581⟩,⟨⟨(R u65 Z430 65),(R Z5071 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R (R (R Z5535 u38 38) u48 48) u93 93),Z1387,Z1387⟩,⟨Z2560,Z6918,Z2560,Z2560⟩,Z3854⟩,⟨⟨(R Z596 u92 92),(R Z5184 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1759 u100 100),(R Z5721 u38 38),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2830,(R Z7172 u116 116),Z2830,Z2830⟩,(R (R Z4286 u48 48) u90 90)⟩,⟨⟨Z888,(R (R (R Z5332 u45 45) u90 90) u93 93),Z888,Z888⟩,⟨(R u7 Z1987 7),(R Z5799 u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7562 u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,(R Z4699 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31014 ok31014)
