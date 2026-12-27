import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s32316 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043735265026314502172) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 1103473178237517846) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453641) (lf 7010456379322219577356) (lf 44535120453641) (lf 44535120453641)) (lf 2056411)) (node (node (lf 95118293049477) (lf 1144016572147777590) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 1103483074781839396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206733) (lf 6493992586751244533782) (lf 15101206733) (lf 15101206733)) (lf 3277083)) (node (node (lf 6641530511650192507012) (lf 13691027532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 1103512762938409016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224362949183415074970) (lf 6789194543922755797030) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162443)) (node (node (lf 981886983818403986) (lf 1103475376321282056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576148527) (lf 6789095448238279049224) (lf 34638576148527) (lf 34638576148527)) (lf 131407411962059) (lf 3416479))) (node (node (node (lf 106663500726404) (lf 98967589650476) (lf 106663500726404) (lf 106663500726404)) (node (lf 12215181474) (lf 1130517865746268182) (lf 12215181474) (lf 12215181474)) (node (lf 128656552321218) (lf 7674638245168773726220) (lf 128656552321218) (lf 128656552321218)) (lf 1148555360443547838)) (node (node (lf 2214731789) (lf 139650191360054) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 1103483074916057126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 7453367393773962166294) (lf 14430134419) (lf 14430134419)) (lf 3260711)) (node (node (lf 118209782161559) (lf 17047388244) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 1103512763743715396) (lf 105015777091735) (lf 105015777091735)) (node (lf 192420910940238) (lf 7453313361573549899818) (lf 192420910940238) (lf 192420910940238)) (lf 3391829)) (node (node (lf 121506840682645) (lf 1103503963624030216) (lf 121506840682645) (lf 121506840682645)) (node (lf 401441) (lf 7674593206973476683784) (lf 401441) (lf 401441)) (lf 61030076833839) (lf 123159664312331))) (node (node (node (lf 10000375941) (lf 1144042959756148780) (lf 10000375941) (lf 10000375941)) (node (lf 1351817) (lf 1103492969715548186) (lf 1351817) (lf 1351817)) (node (lf 114912724082829) (lf 7231817312605183361044) (lf 114912724082829) (lf 114912724082829)) (lf 3227913)) (node (node (lf 10403094675) (lf 8634058113476532584506) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 1130504672948715562) (lf 1450157) (lf 1450157)) (node (lf 12618104422856248672326) (lf 7453376403172240179226) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424565)) (node (node (lf 10330428900450345598996) (lf 128657491050586) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107974297) (lf 1130525566220091472) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321425) (lf 7231979461982978293816) (lf 15101321425) (lf 15101321425)) (lf 3342687)) (node (node (lf 1826971) (lf 1130507969470382092) (lf 1826971) (lf 1826971)) (node (lf 15235375299) (lf 7453367386077380771848) (lf 15235375299) (lf 15235375299)) (lf 974899) (lf 1144016570134511640))) (node (node (node (lf 9740205138888510980100) (lf 116560312827956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 1103490771094913056) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 7231952420594004721684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 14362001480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 1103492971191943216) (lf 1482805) (lf 1482805)) (node (lf 123159665344664) (lf 7305793446681575456800) (lf 123159665344664) (lf 123159665344664)) (lf 3326271)) (node (node (lf 12416458905) (lf 15704342630) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 5682263782215928414216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128658095751330) (lf 8191291225207982391364) (lf 128658095751330) (lf 128658095751330)) (lf 3506539)) (node (node (lf 2886000675) (lf 1103478675661520916) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 7305577262904345001996) (lf 954875284410613892) (lf 954875284410613892)) (lf 1859795) (lf 8633850931400998748188)))) (node (node (node (node (lf 155659) (lf 1144034162589253660) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 1130500273559961622) (lf 12148121765) (lf 12148121765)) (node (lf 1477224663142137864) (lf 6051252709085342334988) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2056381)) (node (node (lf 94568470126724) (lf 112162400469046) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460059301) (lf 1103489671851704356) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 7674584207470803320854) (lf 6107603027) (lf 6107603027)) (lf 3440925)) (node (node (lf 7822230220957683957892) (lf 17047322700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 1103490773108179006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853197) (lf 7453313359374526644262) (lf 14832853197) (lf 14832853197)) (lf 3342667)) (node (node (lf 15944730714125) (lf 1103483072902791176) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 7010483398720960593928) (lf 17114325179) (lf 17114325179)) (lf 9224444023324234498218) (lf 10469212167))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (node (lf 1368229) (lf 1130534358420930582) (lf 1368229) (lf 1368229)) (node (lf 1679437) (lf 7674674273965792755724) (lf 1679437) (lf 1679437)) (lf 3195139)) (node (node (lf 3288473609) (lf 1144042960427237430) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1103489671985922086) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647172) (lf 6051252716781923729434) (lf 186922681647172) (lf 186922681647172)) (lf 3244331)) (node (node (lf 963870386017198226) (lf 1144034166481567830) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7010591510958326464662) (lf 1103496271203270726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862875) (lf 8781505956480817807402) (lf 140202833862875) (lf 140202833862875)) (lf 3539285)) (node (node (lf 6936696433977169445004) (lf 1130485979237498892) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033730115) (lf 7674611221371986198536) (lf 5033730115) (lf 5033730115)) (lf 17047609578) (lf 819211))) (node (node (node (lf 13221666949) (lf 102266661453876) (lf 13221666949) (lf 13221666949)) (node (lf 1515657) (lf 1130534358689366042) (lf 1515657) (lf 1515657)) (node (lf 130305886871693) (lf 6493974571253223391252) (lf 130305886871693) (lf 130305886871693)) (lf 3178765)) (node (node (lf 14161207443) (lf 15033909306) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 1103490771766001706) (lf 3557187603) (lf 3557187603)) (node (lf 14430134423) (lf 7305658338692754096160) (lf 14430134423) (lf 14430134423)) (lf 3359031)) (node (node (lf 101715094462613) (lf 1835108) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 1130534363252768862) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 7305793459875714990136) (lf 123709890896033) (lf 123709890896033)) (lf 3424613)) (node (node (lf 999903581619568790) (lf 1130512367516958732) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55530236715075) (lf 7674755336560062316552) (lf 55530236715075) (lf 55530236715075)) (lf 1666396739890462770) (lf 139648177864728))) (node (node (node (lf 10201669764) (lf 15033860148) (lf 10201669764) (lf 10201669764)) (node (lf 128654404575394) (lf 1103496268653133856) (lf 128654404575394) (lf 128654404575394)) (node (lf 6376005711) (lf 7231979442191768993812) (lf 6376005711) (lf 6376005711)) (lf 3211543)) (node (node (lf 99516339626131) (lf 17047486536) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869908) (lf 1130525564072607792) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1794139) (lf 8781587015776552484896) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 50031738724379) (lf 1130480481410842632) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 7010429355525432049672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 195719848296484) (lf 8191291228506517274698) (lf 195719848296484) (lf 195719848296484)) (lf 3342703)) (node (node (lf 15235063971) (lf 1130507970007253012) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8781316788803793485836) (lf 56630687899719) (lf 56630687899719)) (lf 2007253) (lf 98966515908636)))) (node (node (node (node (lf 548899) (lf 10469802012) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1130507970141470742) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 7231844329804901122060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941725)) (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 1130514568150859812) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 7453250300183650320406) (lf 6107586627) (lf 6107586627)) (lf 3178785)) (node (node (lf 10256632912558071889926) (lf 1053965472334954580) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772698647) (lf 1130517868430622782) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 7231979452087373643814) (lf 15101304989) (lf 15101304989)) (lf 3490125)) (node (node (lf 1279038238836817932) (lf 1103489669972656136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228325409) (lf 6272631650169745866760) (lf 4228325409) (lf 4228325409)) (lf 1941739) (lf 12080021515))) (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 1130496975293464602) (lf 12416508041) (lf 12416508041)) (node (lf 44535388872717) (lf 6789077440436839301140) (lf 44535388872717) (lf 44535388872717)) (lf 3260675)) (node (node (lf 5436219409) (lf 7822338323837052616762) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 1130514568285077542) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 7231844337501482516506) (lf 14295916741) (lf 14295916741)) (lf 3457325)) (node (node (lf 31337759301653) (lf 14362116182) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 1103512763877933126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 7674737340853250474026) (lf 17114603743) (lf 17114603743)) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 1130493675819008012) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 7010591485112017682440) (lf 13356277955) (lf 13356277955)) (lf 1958097) (lf 8043483061248158040088))) (node (node (node (lf 188423) (lf 123157382496308) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 1130496975696117792) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301325) (lf 7305631310497920057364) (lf 121510062301325) (lf 121510062301325)) (lf 3293453)) (node (node (lf 1220629) (lf 12483084346) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1130525563669954602) (lf 12148170915) (lf 12148170915)) (node (lf 14430036119) (lf 7305703374689027883040) (lf 14430036119) (lf 14430036119)) (lf 3391803)) (node (node (lf 10268893321) (lf 17047486566) (lf 10268893321) (lf 10268893321)) (node (lf 1414162721943142426) (lf 6051162634893771505672) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 7674755362948341383224) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 10805813401) (lf 1130525561656688652) (lf 10805813401) (lf 10805813401)) (node (lf 55531042086981) (lf 5903624713299868942348) (lf 55531042086981) (lf 55531042086981)) (lf 2007251) (lf 117657945423896))) (node (node (node (lf 614411) (lf 12080431156) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1103512761327796256) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8781559987581718446100) (lf 6375989319) (lf 6375989319)) (lf 3326231)) (node (node (lf 117108525703317) (lf 15704342600) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447603) (lf 1130507972423172152) (lf 103916265447603) (lf 103916265447603)) (node (lf 1558297154224209946) (lf 7010591500505180471332) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162439)) (node (node (lf 10404369013426299748362) (lf 1103466580228128776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685058221) (lf 5903633718300100444168) (lf 12685058221) (lf 12685058221)) (lf 13208400242012121219110) (lf 3424627)) (node (node (lf 12013887651) (lf 1130525562193559572) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 7010438364923710062604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986798647) (lf 1144014371379658780)))) (node (node (node (node (lf 1597573) (lf 128653330300956) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1130512368188047382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206375243971) (lf 6789149493632830849036) (lf 129206375243971) (lf 129206375243971)) (lf 140204310388927)) (node (node (lf 647185) (lf 1053965470321688630) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 1103512761596231716) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 7231979443291280621590) (lf 14295916739) (lf 14295916739)) (lf 3195173)) (node (node (lf 10256777044238822162438) (lf 14227898452) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 1103492972534120516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8265136760400524181660) (lf 7674728331454972461094) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244369)) (node (node (lf 103914386186389) (lf 1103492968507588616) (lf 103914386186389) (lf 103914386186389)) (node (lf 516129) (lf 7674584199774221926408) (lf 516129) (lf 516129)) (lf 1941677) (lf 589835))) (node (node (node (lf 9463472261) (lf 15033794604) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 1103489671180615706) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920055308) (lf 6051225691885624573972) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3514795)) (node (node (lf 1812127763) (lf 1144030866067587130) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1130534359494672422) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 7305739400187512029210) (lf 14295802005) (lf 14295802005)) (lf 3244337)) (node (node (lf 18143619751945) (lf 17047404630) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 1103503968053215306) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587351) (lf 7305766433879904206896) (lf 17114587351) (lf 17114587351)) (lf 3539291)) (node (node (lf 1564833) (lf 1103478675124649996) (lf 1564833) (lf 1564833)) (node (lf 13624729795) (lf 8781478916191355863048) (lf 13624729795) (lf 13624729795)) (lf 1941681) (lf 98966247473176))) (node (node (node (lf 13745036271621) (lf 8633995059783214399540) (lf 13745036271621) (lf 13745036271621)) (node (lf 58827831861283) (lf 1130504672277626912) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898132676) (lf 6494019607249497178132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244303)) (node (node (lf 46731190542357) (lf 17047175226) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 1130507971886301232) (lf 12282388627) (lf 12282388627)) (node (lf 14430150809) (lf 7453313356075991760928) (lf 14430150809) (lf 14430150809)) (lf 3522875)) (node (node (lf 10268876937) (lf 835684) (lf 10268876937) (lf 10268876937)) (node (lf 103916399648923) (lf 7231754255613330292744) (lf 103916399648923) (lf 103916399648923)) (node (lf 7181492323) (lf 8781532989073698357310) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 123156108116120) (lf 1130491477332590612) (lf 123156108116120) (lf 123156108116120)) (node (lf 116561924366530) (lf 6493920523659648335884) (lf 116561924366530) (lf 116561924366530)) (lf 2023635) (lf 10201366552))) (node (node (node (lf 42334217805837) (lf 7527109351664846848054) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1103475378200330276) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 7010483406417541988374) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3522841)) (node (node (lf 99516339626117) (lf 117661435084876) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996995733) (lf 1130514569493037112) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610245001371) (lf 7674728330355460833316) (lf 122610245001371) (lf 122610245001371)) (lf 3293511)) (node (node (lf 102814874558611) (lf 1103472077786349576) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 7231799291609604079624) (lf 1564735) (lf 1564735)) (lf 1630363545429098570) (lf 3252619)) (node (node (lf 55528357404707) (lf 1103469879702585366) (lf 55528357404707) (lf 55528357404707)) (node (lf 1753287) (lf 7674521151578461880332) (lf 1753287) (lf 1753287)) (lf 16577650871) (lf 1144016570402947100))))) (node (node (node (node (node (lf 155653) (lf 116558702215196) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 1130494776001740822) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 7231817308207136849932) (lf 44535120437257) (lf 44535120437257)) (lf 2056379)) (node (node (lf 112710479093893) (lf 12214403126) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1130504672546062372) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097868) (lf 6789140491931134230550) (lf 15034097868) (lf 15034097868)) (lf 3293467)) (node (node (lf 7822122132367603810436) (lf 13691043916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 1130534360702631992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956382669815962) (lf 7010591501604692099110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195211)) (node (node (lf 1286173) (lf 1130496974085505032) (lf 1286173) (lf 1286173)) (node (lf 1432179320012849198) (lf 7453178234893030866952) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 131407411962027) (lf 3383707))) (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 1103503964563554326) (lf 11879637157) (lf 11879637157)) (node (lf 128657491853515) (lf 7231952416195958210572) (lf 128657491853515) (lf 128657491853515)) (lf 1148555359906676926)) (node (node (lf 3288473613) (lf 12214648886) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 1130504672680280102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 7674728322658879438870) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 12282159251) (lf 1008926177660452950) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 1130534361507938372) (lf 105015642841239) (lf 105015642841239)) (node (lf 192420910907470) (lf 7674674290458467172394) (lf 192420910907470) (lf 192420910907470)) (lf 3424597)) (node (node (lf 103914654638221) (lf 1130525561388253192) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441185969377509408) (lf 6494019600652427411464) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 1648378493627121710) (lf 14362001419))) (node (node (node (lf 11074117765) (lf 17047060524) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 1130514567479771162) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871749) (lf 7305604288900155785236) (lf 130305886871749) (lf 130305886871749)) (lf 3260681)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1130507971483648042) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 7674755346455666966554) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473717)) (node (node (lf 10330428900450345598984) (lf 1144042962843156570) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416639129) (lf 1103512764549021776) (lf 12416639129) (lf 12416639129)) (node (lf 15101321377) (lf 7305766438277950718008) (lf 15101321377) (lf 15101321377)) (lf 3514795)) (node (node (lf 1564823) (lf 1103489670241091596) (lf 1564823) (lf 1564823)) (node (lf 8338874188302428700867) (lf 7674728314962298044424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811091) (lf 981868287690866712))) (node (node (node (lf 9740205143286557491204) (lf 117659824472116) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 1130512368859136032) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 7305739396888977145876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3227925)) (node (node (lf 83418980732527781374738436) (lf 14630469704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 1130514568956166192) (lf 31339638579237) (lf 31339638579237)) (node (lf 14363033752) (lf 7453367399271520305184) (lf 14363033752) (lf 14363033752)) (lf 3350935)) (node (node (lf 12416393353) (lf 2080870) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 5903624711100845686792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 195719848542276) (lf 7674755370644922777670) (lf 195719848542276) (lf 195719848542276)) (lf 3539307)) (node (node (lf 11208532131) (lf 1103483073708097556) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 7453151215494289850380) (lf 116561924366468) (lf 116561924366468)) (lf 1859763) (lf 94568469331996)))) (node (node (node (node (lf 286731) (lf 15033663516) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 1103483073842315286) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 6125039685380314759180) (lf 1663051) (lf 1663051)) (lf 2007277)) (node (node (lf 112160656171140) (lf 8634031089679745056822) (lf 112160656171140) (lf 112160656171140)) (node (lf 95119232770189) (lf 1130511269615927332) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 6789149499130388987926) (lf 6107619411) (lf 6107619411)) (lf 3473693)) (node (node (lf 7822230220957885309060) (lf 117661971955796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 1130512370872401982) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 7674674288259443916838) (lf 14832853149) (lf 14832853149)) (lf 3375437)) (node (node (lf 18143888187405) (lf 1130504670667014152) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 7231844327605877866504) (lf 17114325175) (lf 17114325175)) (lf 9224444023324234301610) (lf 10469212171))) (node (node (node (lf 4630585349) (lf 11543314476) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 1130491477735243802) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921925) (lf 7231979437793722482700) (lf 44535388921925) (lf 44535388921925)) (lf 3219847)) (node (node (lf 5435957257) (lf 17047142454) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 1130511269750145062) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647124) (lf 6125039693076896153626) (lf 186922681647124) (lf 186922681647124)) (lf 3309867)) (node (node (lf 1253401) (lf 1053965472469172310) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1130517868967493702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321435) (lf 7305793452179133595690) (lf 15101321435) (lf 15101321435)) (lf 3359063)) (node (node (lf 8117288054694580748428) (lf 1130488178260787212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 7231916385199915925512) (lf 5033746499) (lf 5033746499)) (lf 1958125) (lf 15704342539))) (node (node (node (lf 13221798021) (lf 918833285130944564) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 1103472079396962336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121510062301381) (lf 6789122476433113088020) (lf 121510062301381) (lf 121510062301381)) (lf 3195149)) (node (node (lf 12013756563) (lf 139653010636858) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1130512369530224682) (lf 3959873587) (lf 3959873587)) (node (lf 14967038151) (lf 7453250305681208459296) (lf 14967038151) (lf 14967038151)) (lf 3408183)) (node (node (lf 10268893333) (lf 17047486564) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 5460866824533992112136) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101206689) (lf 7453367412465659838520) (lf 15101206689) (lf 15101206689)) (lf 3457381)) (node (node (lf 1318945) (lf 1130514566540247052) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 8191291192222633558024) (lf 46734412161093) (lf 46734412161093)) (lf 2023669) (lf 112160387203096))) (node (node (node (lf 106507) (lf 1053941275965554740) (lf 106507) (lf 106507)) (node (lf 128655344107691) (lf 1130517866417356832) (lf 128655344107691) (lf 128655344107691)) (node (lf 5302214727) (lf 7453367392674450538516) (lf 5302214727) (lf 5302214727)) (lf 3227927)) (node (node (lf 117110136283283) (lf 819272) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 1103512762401538096) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232909840411) (lf 6789149506826970382372) (lf 52232909840411) (lf 52232909840411)) (lf 3195205)) (node (node (lf 10404224881745549475850) (lf 1103463281693196296) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107381) (lf 7231790284410349322248) (lf 12685107381) (lf 12685107381)) (lf 61029808365607) (lf 3482023)) (node (node (lf 11476983971) (lf 1103489670777962516) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 6051207673089068548108) (lf 56630687883331) (lf 56630687883331)) (lf 2007221) (lf 8043600157037493141532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139648446529564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1103489670912180246) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 7305631306099873546252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941693)) (node (node (lf 139275) (lf 1144031965310795830) (lf 139275) (lf 139275)) (node (lf 103915728511117) (lf 1103496268921569316) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586579) (lf 7010591492808599076886) (lf 6107586579) (lf 6107586579)) (lf 3211553)) (node (node (lf 10256777027746147745798) (lf 15034122324) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 30239992635415) (lf 1130525565012131902) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 7305766428382346068006) (lf 14832804045) (lf 14832804045)) (lf 3539277)) (node (node (lf 1279039888305586188) (lf 1130511267736879112) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 516153) (lf 6493992579054663139336) (lf 516153) (lf 516153)) (lf 15906726093) (lf 139650190983179))) (node (node (node (lf 2483200005) (lf 117659287601196) (lf 2483200005) (lf 2483200005)) (node (lf 1515687) (lf 1130500273828397082) (lf 1515687) (lf 1515687)) (node (lf 1495239061920104516) (lf 7010438369321756573716) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293443)) (node (node (lf 1204243) (lf 112162668904506) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1103496269055787046) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 7305631313796454940698) (lf 14295916693) (lf 14295916693)) (lf 3522861)) (node (node (lf 18143619768329) (lf 1053959967663243350) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 1130534361642156102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612375) (lf 7305739412282139934768) (lf 140202699612375) (lf 140202699612375)) (lf 3440987)) (node (node (lf 8117414157133615890572) (lf 1130494775330652172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 7231952413996934955016) (lf 13624713411) (lf 13624713411)) (lf 1958065) (lf 85772107743256))) (node (node (node (lf 319495) (lf 98962757976116) (lf 319495) (lf 319495)) (node (lf 58826892337187) (lf 1103478676466827296) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323533) (lf 7453205263087864905748) (lf 130306155323533) (lf 130306155323533)) (lf 3326221)) (node (node (lf 15944596496403) (lf 139650459811898) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 1130534359763107882) (lf 12148170899) (lf 12148170899)) (node (lf 16577650839) (lf 7010591498306157215776) (lf 16577650839) (lf 16577650839)) (lf 3440955)) (node (node (lf 12416393367) (lf 15705309290) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 6272523563778688778248) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181475939) (lf 7305793463174249873470) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 15100813469) (lf 1130534357749841932) (lf 15100813469) (lf 15100813469)) (node (lf 97926090784102505085681668) (lf 6051198665889813790732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2007219) (lf 119856968712216))) (node (node (node (lf 1155085) (lf 128654940913716) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1130534359092019232) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 6272586621870053474326) (lf 7449731143) (lf 7449731143)) (lf 3408153)) (node (node (lf 99516071190661) (lf 2080840) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 1103489673193881656) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558295504352788506) (lf 7453313358275015016484) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211591)) (node (node (lf 10537361555) (lf 1130488177992351752) (lf 10537361555) (lf 10537361555)) (node (lf 12685058205) (lf 6493929528659879837704) (lf 12685058205) (lf 12685058205)) (lf 13208400238163494748198) (lf 3473779)) (node (node (lf 15235113123) (lf 1103512760522489876) (lf 15235113123) (lf 15235113123)) (node (lf 14362927298) (lf 7231799293808627335180) (lf 14362927298) (lf 14362927298)) (lf 7986667575) (lf 7822257242551085383708)))) (node (node (node (node (lf 1335443) (lf 1144042958682406940) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 1103492969447112726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314784459) (lf 7453232280287582666764) (lf 129207314784459) (lf 129207314784459)) (lf 140204310257855)) (node (node (lf 385035) (lf 15033876534) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 1130534359360454692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 7305766419586253045782) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 100615582834835) (lf 1053958868151615572) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091763) (lf 1103496271069052996) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 7674737338654227218470) (lf 1826911) (lf 1826911)) (lf 3260753)) (node (node (lf 103914386186381) (lf 1130514566271811592) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825606689) (lf 6789149491433807593480) (lf 3825606689) (lf 3825606689)) (lf 15906480301) (lf 13690830855))) (node (node (node (lf 10000343173) (lf 11543543852) (lf 10000343173) (lf 10000343173)) (node (lf 1450149) (lf 1130511268944838682) (lf 1450149) (lf 1450149)) (node (lf 114912724082885) (lf 6125012668180596998164) (lf 114912724082885) (lf 114912724082885)) (lf 3383707)) (node (node (lf 3422740499) (lf 8043744288718243676218) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 1103478677137915946) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 7453313352777456877594) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309873)) (node (node (lf 31338296188949) (lf 15034171482) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825655833) (lf 1130525565817438282) (lf 3825655833) (lf 3825655833)) (node (lf 1144037465621479638) (lf 7305793455477668479024) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244383)) (node (node (lf 1826977) (lf 1130500272888872972) (lf 1826977) (lf 1826977)) (node (lf 14161600707) (lf 7231979435594699227144) (lf 14161600707) (lf 14161600707)) (lf 15906513073) (lf 100065759117336))) (node (node (node (lf 40133852274697) (lf 112162266251316) (lf 40133852274697) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 1130507970812559392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 7453277320681902964756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3260687)) (node (node (lf 46732801155093) (lf 981896874993221704) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 1103489672657010736) (lf 12550824099) (lf 12550824099)) (node (lf 15101255833) (lf 7674674284960909033504) (lf 15101255833) (lf 15101255833)) (lf 3211583)) (node (node (lf 12416393365) (lf 15704342628) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 7453115184498247565320) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913024035) (lf 7674737351848366751806) (lf 6913024035) (lf 6913024035)) (lf 3391851)) (node (node (lf 1335331) (lf 1103472078591655956) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 6789068428839538032652) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023603) (lf 10201382936))) (node (node (node (lf 80999653353768227677749252) (lf 837769592960401462) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 1130496975964553252) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396576851988690042896) (lf 7231844335302459260950) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162395)) (node (node (lf 117108525670533) (lf 119860458373196) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 1103496270263746616) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 7674737337554715590692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342663)) (node (node (lf 120409073885339) (lf 1130493675550572552) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 7305586267904576503816) (lf 4228341815) (lf 4228341815)) (lf 1630363545429098538) (lf 3449251)) (node (node (lf 55528894275619) (lf 1130491477466808342) (lf 55528894275619) (lf 55528894275619)) (node (lf 14362927298) (lf 6051225687487578062860) (lf 14362927298) (lf 14362927298)) (lf 139654554370230) (lf 10469572636))))) (node (node (node (node (node (lf 286725) (lf 117658213859356) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 1130496975025029142) (lf 11611185315) (lf 11611185315)) (node (lf 1477224663142154308) (lf 7305604284502109274124) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2056429)) (node (node (lf 112711552835717) (lf 139650191130678) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 1103486373316771876) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 7010501420816051503126) (lf 1728595) (lf 1728595)) (lf 3326235)) (node (node (lf 7822230220957885309074) (lf 128656551526476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 1103489673596534846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305051) (lf 7231952430489609371686) (lf 15101305051) (lf 15101305051)) (lf 3244363)) (node (node (lf 18143888236565) (lf 1103478674856214536) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325111) (lf 6493974564656153624584) (lf 12819325111) (lf 12819325111)) (lf 131407411765419) (lf 10200743943))) (node (node (node (lf 872488965) (lf 1144014372453400620) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 1130525562327777302) (lf 12416508069) (lf 12416508069)) (node (lf 1053962173263995074) (lf 7305739392490930634764) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3162371)) (node (node (lf 5435957261) (lf 139650191376438) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 1103486373450989606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 7674737329858134196246) (lf 14698569875) (lf 14698569875)) (lf 3162411)) (node (node (lf 118209782145171) (lf 8634058128869695373398) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 1103492972668338246) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576312102422495310) (lf 7231979454286396899370) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3473749)) (node (node (lf 103914386137229) (lf 1103512759717183496) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 6789167505832317108232) (lf 1597507) (lf 1597507)) (lf 13503516619794991923246) (lf 14630469643))) (node (node (node (lf 13221601413) (lf 8043600170231632674868) (lf 13221601413) (lf 13221601413)) (node (lf 1515697) (lf 1130517866014703642) (lf 1515697) (lf 1515697)) (node (lf 112713566560397) (lf 6051252713483388846100) (lf 112713566560397) (lf 112713566560397)) (lf 3293449)) (node (node (lf 14161191059) (lf 1144034164602519610) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1103489672254357546) (lf 3691421747) (lf 3691421747)) (node (lf 14967038163) (lf 7305649331493499338784) (lf 14967038163) (lf 14967038163)) (lf 3506485)) (node (node (lf 10330428900450345582600) (lf 17047437402) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416622745) (lf 1130534362313244752) (lf 12416622745) (lf 12416622745)) (node (lf 15101305041) (lf 7453340390867895566392) (lf 15101305041) (lf 15101305041)) (lf 3375461)) (node (node (lf 1826967) (lf 1130511268005314572) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 8191237149027105013768) (lf 1613893) (lf 1613893)) (lf 811059) (lf 123155503448088))) (node (node (node (lf 9740205143287027277830) (lf 119858847760436) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129205167022243) (lf 1103492970118201376) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 7674674278363839266836) (lf 5436465227) (lf 5436465227)) (lf 3277077)) (node (node (lf 99516071190675) (lf 139652607197256) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 1103496269726875696) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034138776) (lf 7674728328156437577760) (lf 15034138776) (lf 15034138776)) (lf 3408193)) (node (node (lf 6789122479188201341064) (lf 17047568490) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150619963546) (lf 6493920521460625080328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 195719848542244) (lf 8191264204709729747014) (lf 195719848542244) (lf 195719848542244)) (lf 3285391)) (node (node (lf 11476967587) (lf 1130504671472320532) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7674512144379207122956) (lf 1630279) (lf 1630279)) (lf 1728691) (lf 8043591149838238384156)))) (node (node (node (node (lf 286739) (lf 139653010391068) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 1130504671606538262) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 6789122472035066576908) (lf 58829979623499) (lf 58829979623499)) (lf 2007261)) (node (node (lf 112161729912964) (lf 116560447045686) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915460059277) (lf 1103490771363348516) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839151171) (lf 7453232285785140805654) (lf 5839151171) (lf 5839151171)) (lf 3490077)) (node (node (lf 1237015) (lf 119860995244116) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 1130514569895690302) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305045) (lf 8191183122324250886182) (lf 15101305045) (lf 15101305045)) (lf 3440973)) (node (node (lf 1279039888305635348) (lf 1103486371437723656) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 139650796044470) (lf 7305631303900850290696) (lf 139650796044470) (lf 139650796044470)) (lf 9224435015574619766954) (lf 11543085067))) (node (node (node (lf 1409392645) (lf 112161729380396) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 1130493676758532122) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 5903633724897170210836) (lf 44535388921869) (lf 44535388921869)) (lf 3227907)) (node (node (lf 3288604689) (lf 12482838586) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1103490771497566246) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 6789122479731647971354) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375405)) (node (node (lf 18143619768341) (lf 15034138710) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 1103503967784779846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862871) (lf 7453367404769078444074) (lf 140202833862871) (lf 140202833862871)) (lf 3408215)) (node (node (lf 8117414157133615939732) (lf 1130491476795719692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5570650179) (lf 7305703361494888349704) (lf 5570650179) (lf 5570650179)) (lf 16040960209) (lf 2080775))) (node (node (node (lf 7231862348606289805445) (lf 954862082686779444) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1130493677161185312) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 7010483405318030360596) (lf 130306155323589) (lf 130306155323589)) (lf 3244301)) (node (node (lf 14161240211) (lf 12483067962) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1130514568553513002) (lf 12282405043) (lf 12282405043)) (node (lf 14967038103) (lf 6789194540624220913696) (lf 14967038103) (lf 14967038103)) (lf 3424567)) (node (node (lf 88520954929289) (lf 128657893703782) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629418) (lf 5682227753418909384712) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1013431976714698912) (lf 7674728341350577111096) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506533)) (node (node (lf 2214830105) (lf 1103496267310956556) (lf 2214830105) (lf 2214830105)) (node (lf 55530505183301) (lf 5534689831825006821388) (lf 55530505183301) (lf 55530505183301)) (lf 2056437) (lf 8043735262827291246616))) (node (node (node (lf 221195) (lf 12080414772) (lf 221195) (lf 221195)) (node (lf 1053944578930204834) (lf 1103503965234642976) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989323) (lf 7453376399873705295892) (lf 6375989323) (lf 6375989323)) (lf 3277079)) (node (node (lf 86321931657349) (lf 17046470728) (lf 86321931657349) (lf 86321931657349)) (node (lf 1387137825643986964) (lf 1130534360165761072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 7010510435711887654948) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227973)) (node (node (lf 10404368996933625331722) (lf 1103464381204840456) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685107373) (lf 7453151213295266594824) (lf 12685107373) (lf 12685107373)) (lf 61029808136231) (lf 3359091)) (node (node (lf 12013854883) (lf 1103490770289606676) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 6272568601973985820684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023543) (lf 8633895967397272535068)))) (node (node (node (node (lf 1204357) (lf 1053928081826037788) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1130511268676403222) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 7453205258689818394636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1810621)) (node (node (lf 139271) (lf 119858981978166) (lf 139271) (lf 139271)) (node (lf 130304007577741) (lf 1103503965503078436) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 7453313350578433622038) (lf 14430150867) (lf 14430150867)) (lf 3244321)) (node (node (lf 84023517546404981246148614) (lf 139653010849876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1130534361105285182) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 7453340380972290916390) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 88521223397517) (lf 1103490769484300296) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228259873) (lf 7231862342004387381256) (lf 4228259873) (lf 4228259873)) (lf 15906726061) (lf 12482723851))) (node (node (node (lf 4630683653) (lf 8634058105779951190060) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 1130504671874973722) (lf 1368201) (lf 1368201)) (node (lf 1495239061920104460) (lf 7305586274501646270484) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3318163)) (node (node (lf 1543675923) (lf 1008922877246472250) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 1130517866820010022) (lf 4228243495) (lf 4228243495)) (node (lf 14832804037) (lf 7453205266386399789082) (lf 14832804037) (lf 14832804037)) (lf 3178801)) (node (node (lf 31338296188951) (lf 14362132566) (lf 31338296188951) (lf 31338296188951)) (node (lf 1515577) (lf 1103496271471706186) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 7674674293757002055728) (lf 14967070935) (lf 14967070935)) (lf 3473755)) (node (node (lf 1319067) (lf 1103475376589717516) (lf 1319067) (lf 1319067)) (node (lf 14161584323) (lf 7305739390291907379208) (lf 14161584323) (lf 14161584323)) (lf 16040730801) (lf 94568200896536))) (node (node (node (lf 581639) (lf 98962892193844) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 1130500274231050272) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 6789149498030877360148) (lf 121509793800333) (lf 121509793800333)) (lf 3162383)) (node (node (lf 46732801122323) (lf 128655343566906) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 1103483075587145776) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 7231952427191074488352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473723)) (node (node (lf 88520954912905) (lf 139653682036842) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559963) (lf 6493884492663606050824) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778806339) (lf 7453367415764194721854) (lf 6778806339) (lf 6778806339)) (lf 3457383)) (node (node (lf 15100813465) (lf 1130485979774369812) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289283) (lf 6124985642184786214924) (lf 117111747289283) (lf 117111747289283)) (lf 2056439) (lf 15033630744))) (node (node (node (lf 42333143965709) (lf 1144042960293019700) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 1103473179177041956) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 6493974572352735019030) (lf 7449862223) (lf 7449862223)) (lf 3424537)) (node (node (lf 117108257235077) (lf 1008922878454431820) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 1103490772705525816) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 7231979450987862016036) (lf 121510733373595) (lf 121510733373595)) (lf 3227975)) (node (node (lf 12550643867) (lf 1103469878763061256) (lf 12550643867) (lf 12550643867)) (node (lf 12684992669) (lf 6789077433839769534472) (lf 12684992669) (lf 12684992669)) (lf 1925227) (lf 3506547)) (node (node (lf 8338730055520019054755) (lf 1130534358286712852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630402) (lf 7305586270103599759372) (lf 1630402) (lf 1630402)) (lf 17114783959) (lf 1008908581581832220)))) (node (node (node (node (lf 1597587) (lf 17046929436) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1130514567211335702) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 7305676342096147333132) (lf 129207314768067) (lf 129207314768067)) (lf 1148555360443678942)) (node (node (lf 9961593105863934033926) (lf 139653010604086) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8707709976289488486564) (lf 1130496976098770982) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 7453340372176197894166) (lf 14698602707) (lf 14698602707)) (lf 3211559)) (node (node (lf 12282175639) (lf 14227914836) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957911) (lf 1103503967650562116) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909938767) (lf 7305703380186586021930) (lf 52232909938767) (lf 52232909938767)) (lf 3342673)) (node (node (lf 88521223348365) (lf 1103496267042521096) (lf 88521223348365) (lf 88521223348365)) (node (lf 466993) (lf 7231871349203642138632) (lf 466993) (lf 466993)) (lf 1957999) (lf 13690830859))) (node (node (node (lf 11074084997) (lf 11543560236) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 1103490770692259866) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301387) (lf 6789095454835348815892) (lf 121510062301387) (lf 121510062301387)) (lf 3178761)) (node (node (lf 5570224147) (lf 117660227125306) (lf 5570224147) (lf 5570224147)) (node (lf 3288702993) (lf 1130500274902138922) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 7674674281662374150170) (lf 1761367) (lf 1761367)) (lf 3375413)) (node (node (lf 31337759285257) (lf 14630551642) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 1103512764146368586) (lf 3825639449) (lf 3825639449)) (node (lf 15101321437) (lf 7674728336952530599984) (lf 15101321437) (lf 15101321437)) (lf 3277151)) (node (node (lf 1269911) (lf 1103483073171226636) (lf 1269911) (lf 1269911)) (node (lf 15235342531) (lf 7305766411889671651336) (lf 15235342531) (lf 15235342531)) (lf 1712305) (lf 1144014371111223320))) (node (node (node (lf 9739988966106397196292) (lf 8043735278220454035508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 1103489671583268896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 8781442893991406600212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293455)) (node (node (lf 46732801187861) (lf 13690830920) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1103490772168654896) (lf 12550824083) (lf 12550824083)) (node (lf 15101239449) (lf 7231979448788838760480) (lf 15101239449) (lf 15101239449)) (lf 3277119)) (node (node (lf 101715631349897) (lf 139653681070180) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 7674476113383164837896) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442819) (lf 8191246189211708604484) (lf 15772442819) (lf 15772442819)) (lf 3441003)) (node (node (lf 2617548835) (lf 1130493676355878932) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 7010429357724455305228) (lf 112163408068740) (lf 112163408068740)) (lf 2056403) (lf 128653061865496))) (node (node (node (lf 81000833945388945089052676) (lf 8633913996089433210934) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 1103478676735262756) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1513254010252525584) (lf 6125057705276382412822) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3195163)) (node (node (lf 117110136348821) (lf 123158993338444) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 1103503966845255736) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675162) (lf 6789167522324991524902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408201)) (node (node (lf 12550627475) (lf 1103473177297993736) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 7674521149379438624776) (lf 4228341807) (lf 4228341807)) (lf 1630363545428901930) (lf 3187075)) (node (node (lf 55528894341157) (lf 1103472078725873686) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 6125012663782550487052) (lf 44535120453701) (lf 44535120453701)) (lf 2089211) (lf 8633995046589074866204))))) (node (node (node (node (node (lf 548869) (lf 119857237147676) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 1103478675795738646) (lf 12148056227) (lf 12148056227)) (node (lf 1477220814650114056) (lf 7453178237092054122508) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 2056413)) (node (node (lf 112711552966797) (lf 7822338321638029361206) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1130507971080994852) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 7231862349700968775702) (lf 5839167571) (lf 5839167571)) (lf 3375389)) (node (node (lf 7822230218758660702340) (lf 1144042961903632460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 1130511271360757822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853205) (lf 7305739406784581795878) (lf 14832853205) (lf 14832853205)) (lf 3260747)) (node (node (lf 18143888236557) (lf 1130500272620437512) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866551) (lf 6789122469836043321352) (lf 140200551866551) (lf 140200551866551)) (lf 9224444023324234498250) (lf 10200743947))) (node (node (node (lf 1409359877) (lf 8043618180232095678508) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 1103512760656707606) (lf 11208532105) (lf 11208532105)) (node (lf 128657491845314) (lf 7453313345080875483148) (lf 128657491845314) (lf 128657491845314)) (lf 3187075)) (node (node (lf 2214731785) (lf 128655075131446) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1130507971215212582) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7674755344256643710998) (lf 1744981) (lf 1744981)) (lf 3195179)) (node (node (lf 14429905047) (lf 119861129461846) (lf 14429905047) (lf 14429905047)) (node (lf 135802505322663) (lf 1130514570432561222) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195735) (lf 7453340383171314171946) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 121506572181645) (lf 1130534357481406472) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 7305676339897124077576) (lf 4765294659) (lf 4765294659)) (lf 17114718443) (lf 1835019))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (node (lf 1450121) (lf 1130525562596212762) (lf 1450121) (lf 1450121)) (node (lf 121509793849485) (lf 6125039689778361270292) (lf 121509793849485) (lf 121509793849485)) (lf 3326217)) (node (node (lf 12013723795) (lf 1053965470590124090) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1130511270018580522) (lf 3959857203) (lf 3959857203)) (node (lf 14430134471) (lf 6789149504627947126816) (lf 14430134471) (lf 14430134471)) (lf 3522869)) (node (node (lf 88520954929301) (lf 128657893703780) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717040857240) (lf 1103512765488545886) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101304993) (lf 7674701319752812838968) (lf 15101304993) (lf 15101304993)) (lf 3391845)) (node (node (lf 1827007) (lf 1103490769752735756) (lf 1827007) (lf 1827007)) (node (lf 46734143692867) (lf 8191246156226359771144) (lf 46734143692867) (lf 46734143692867)) (lf 679987) (lf 10201137176))) (node (node (node (lf 10268778629) (lf 1053965470187470900) (lf 10268778629) (lf 10268778629)) (node (lf 102266125508770) (lf 1130514567882424352) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465223) (lf 8191183112428646236180) (lf 5436465223) (lf 5436465223)) (lf 3162391)) (node (node (lf 117108257235091) (lf 1835080) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387139475112869924) (lf 1103503966308384816) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15034122392) (lf 7674737335355692335136) (lf 15034122392) (lf 15034122392)) (lf 3522881)) (node (node (lf 1269787) (lf 1103458883646619656) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 6789068426640514777096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1603336999258325028) (lf 8191291226307494019142) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 12013838499) (lf 1103486372243030036) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 8191020978444014092300) (lf 56630151028807) (lf 56630151028807)) (lf 9224480056518695862450) (lf 8633886960198017777692)))) (node (node (node (node (lf 548883) (lf 1053928081826021404) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 1103486372377247766) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979639883) (lf 7010483400919983849484) (lf 58829979639883) (lf 58829979639883)) (lf 2007229)) (node (node (lf 112161730035853) (lf 1144030865799151670) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915728511141) (lf 1130512369127571492) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 6494019608349008805910) (lf 5839151123) (lf 5839151123)) (lf 3522845)) (node (node (lf 47832447000599) (lf 123159530209364) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930775) (lf 1103496270666399806) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101305037) (lf 8781478932684030279718) (lf 15101305037) (lf 15101305037)) (lf 3457357)) (node (node (lf 1279039888305635340) (lf 1130507969201946632) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228325425) (lf 7674566185375712411656) (lf 4228325425) (lf 4228325425)) (lf 9224444022773874507946) (lf 12080021511))) (node (node (node (lf 2483134469) (lf 8634031084182186917932) (lf 2483134469) (lf 2483134469)) (node (lf 1450151) (lf 1130494776270176282) (lf 1450151) (lf 1450151)) (node (lf 42336231399437) (lf 6493929535256949604372) (lf 42336231399437) (lf 42336231399437)) (lf 3252619)) (node (node (lf 5436088337) (lf 139650459566138) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1130512369261789222) (lf 3154468903) (lf 3154468903)) (node (lf 186922681532436) (lf 7010483408616565243930) (lf 186922681532436) (lf 186922681532436)) (lf 3440941)) (node (node (lf 13745439023113) (lf 139653010866262) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 1130525565549002822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321431) (lf 7674728333653995716650) (lf 15101321431) (lf 15101321431)) (lf 3490135)) (node (node (lf 8117414157133615939724) (lf 1103472078054785036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6644392003) (lf 7674638242969750470664) (lf 6644392003) (lf 6644392003)) (lf 16040960177) (lf 2080779))) (node (node (node (lf 73735) (lf 963869282075738164) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 1130494776672829472) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 7231844334202947633172) (lf 114912724033677) (lf 114912724033677)) (lf 3260685)) (node (node (lf 7748434236364146507923) (lf 139650459795514) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1130517867088445482) (lf 12550840499) (lf 12550840499)) (node (lf 16577650887) (lf 7231916398394055458848) (lf 16577650887) (lf 16577650887)) (lf 3359035)) (node (node (lf 10805780631) (lf 1835110) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629402) (lf 5903588682303826657288) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 7674737348549831868472) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 1297054836503805968) (lf 1103503963892465676) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55531042054213) (lf 5682263784414951669772) (lf 55531042054213) (lf 55531042054213)) (lf 2007267) (lf 116558433779736))) (node (node (node (lf 352267) (lf 1053941275965571124) (lf 352267) (lf 352267)) (node (lf 128655344099490) (lf 1130525562998865952) (lf 128655344099490) (lf 128655344099490)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 3293463)) (node (node (lf 99516339658901) (lf 835656) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387139475112755220) (lf 1103486374658949176) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558297154224275482) (lf 7305676355290286866468) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342661)) (node (node (lf 10404369013426366930954) (lf 1130485978969063432) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107357) (lf 7674512142180183867400) (lf 12685107357) (lf 12685107357)) (lf 13208400242012121219142) (lf 3391859)) (node (node (lf 15235080355) (lf 1103496267847827476) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 6493929530858903093260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986798679) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 10469818396) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1103490770423824406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 7674566187574735667212) (lf 120410282221763) (lf 120410282221763)) (lf 1126034063100707004)) (node (node (lf 385041) (lf 1144034164334084150) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 1130525563267301412) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 7674674279463350894614) (lf 14698586323) (lf 14698586323)) (lf 3277089)) (node (node (lf 10256777044238889312262) (lf 1053958868151599188) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 65424633159703) (lf 1103490773510832196) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832738461) (lf 7305793449980110340134) (lf 14832738461) (lf 14832738461)) (lf 3211601)) (node (node (lf 86322065875085) (lf 1130512367248523272) (lf 86322065875085) (lf 86322065875085)) (node (lf 516145) (lf 7305649318299359805448) (lf 516145) (lf 516145)) (lf 1941709) (lf 589831))) (node (node (node (lf 4630814725) (lf 119858310889516) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 1130507970409906202) (lf 12416589989) (lf 12416589989)) (node (lf 1495237412451287052) (lf 7674521155976508391444) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3350935)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1130525563401519142) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 6789149501329412243482) (lf 14832803989) (lf 14832803989)) (lf 3211569)) (node (node (lf 31337759301641) (lf 128657222615126) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 1130517869235929162) (lf 3825655861) (lf 3825655861)) (node (lf 17114587355) (lf 7231979457584931782704) (lf 17114587355) (lf 17114587355)) (lf 3490139)) (node (node (lf 1319063) (lf 1130496974353940492) (lf 1319063) (lf 1319063)) (node (lf 15235326147) (lf 7674674271766769500168) (lf 15235326147) (lf 15235326147)) (lf 1941713) (lf 8043591147639215128600))) (node (node (node (lf 1122313) (lf 12080185396) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 1103483074513403936) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 7453232284685629177876) (lf 130305886822541) (lf 130305886822541)) (lf 3211535)) (node (node (lf 29139004497941) (lf 1144042960695672890) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 1130504673351368752) (lf 12282388643) (lf 12282388643)) (node (lf 15101255893) (lf 7305739403486046912544) (lf 15101255893) (lf 15101255893)) (lf 3506491)) (node (node (lf 10805780629) (lf 2080992) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648939) (lf 6789032397843495747592) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778806307) (lf 7674728344649111994430) (lf 6778806307) (lf 6778806307)) (lf 3506535)) (node (node (lf 123705863938201) (lf 1103469879568367636) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 6272559594774731063308) (lf 117111747289221) (lf 117111747289221)) (lf 2023651) (lf 139653010358296))) (node (node (node (lf 42333143932933) (lf 17047126068) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 1130494776941264932) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 6789122477532624715798) (lf 1712209) (lf 1712209)) (lf 3490073)) (node (node (lf 117110136316053) (lf 116561923440716) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995749) (lf 1130512370469748792) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066955) (lf 7305793448880598712356) (lf 122610245066955) (lf 122610245066955)) (lf 3260743)) (node (node (lf 14698127515) (lf 1130491476527284232) (lf 14698127515) (lf 14698127515)) (node (lf 851282596235411612) (lf 7010438362724686807048) (lf 851282596235411612) (lf 851282596235411612)) (lf 61030076604459) (lf 3539315)) (node (node (lf 1351717) (lf 1130488178931875862) (lf 1351717) (lf 1351717)) (node (lf 14362927298) (lf 7453160222693544607756) (lf 14362927298) (lf 14362927298)) (lf 17114783927) (lf 102265050841116)))) (node (node (node (node (lf 1597603) (lf 8633886968994110799916) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 1103496267982045206) (lf 12282290339) (lf 12282290339)) (node (lf 119860459299010) (lf 6789194529629104635916) (lf 119860459299010) (lf 119860459299010)) (lf 1148555360443678910)) (node (node (lf 1140957193) (lf 12214632502) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 1130500274633703462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 7305793441184017317910) (lf 14430134467) (lf 14430134467)) (lf 3227943)) (node (node (lf 14429659287) (lf 128657088397396) (lf 14429659287) (lf 14429659287)) (node (lf 105015777091751) (lf 1130525565414785092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576312102422495310) (lf 7305739408983605051434) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3375445)) (node (node (lf 103914654638229) (lf 1130517864806744072) (lf 103914654638229) (lf 103914654638229)) (node (lf 466977) (lf 7305658325498614562824) (lf 466977) (lf 466977)) (lf 61030076833871) (lf 14227767307))) (node (node (node (lf 13221568645) (lf 128654404042796) (lf 13221568645) (lf 13221568645)) (node (lf 1515685) (lf 1130512368456482842) (lf 1515685) (lf 1515685)) (node (lf 130306155323595) (lf 7010456383720266088468) (lf 130306155323595) (lf 130306155323595)) (lf 3211529)) (node (node (lf 10134659219) (lf 1144031965579231290) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 1103483075184492586) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 7231979445490303877146) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 31338296188937) (lf 14630568026) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416639157) (lf 1130534361910591562) (lf 12416639157) (lf 12416639157)) (node (lf 123710025212113) (lf 7674737344151785357360) (lf 123710025212113) (lf 123710025212113)) (lf 3318163)) (node (node (lf 1564827) (lf 1130504670935449612) (lf 1564827) (lf 1564827)) (node (lf 14161633475) (lf 7674701293364533772296) (lf 14161633475) (lf 14161633475)) (lf 130857723101360) (lf 102264782405656))) (node (node (node (lf 79791760533807327459983364) (lf 1008922876843819060) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 1130511269347491872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132620) (lf 7010591491709087449108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3326223)) (node (node (lf 46732801122309) (lf 14227767368) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 1130512369932877872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15034138836) (lf 7305766425083811184672) (lf 15034138836) (lf 15034138836)) (lf 3309887)) (node (node (lf 10805780617) (lf 2080868) (lf 10805780617) (lf 10805780617)) (node (lf 105015911211163) (lf 5534689829625983565832) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442787) (lf 8781541999571487998020) (lf 15772442787) (lf 15772442787)) (lf 3457387)) (node (node (lf 2885984291) (lf 1130494775867523092) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 7231790286609372577804) (lf 116561454579844) (lf 116561454579844)) (lf 2056371) (lf 17046896664))) (node (node (node (lf 81000834017446539126980612) (lf 102266795671606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1130500274499485732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1513254010252492816) (lf 6272631657866327261206) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3244315)) (node (node (lf 117110136283269) (lf 15034056780) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 1130525564609478712) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029609626) (lf 7453250308979743342630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490121)) (node (node (lf 14698373275) (lf 1130494775062216712) (lf 14698373275) (lf 14698373275)) (node (lf 4228309039) (lf 5903651732698609958920) (lf 4228309039) (lf 4228309039)) (lf 1630361895557480490) (lf 3219847)) (node (node (lf 55528357404677) (lf 1130493676490096662) (lf 55528357404677) (lf 55528357404677)) (node (lf 40136939708425) (lf 6789095450437302304780) (lf 40136939708425) (lf 40136939708425)) (lf 2056427) (lf 112160655638556))))))
set_option maxRecDepth 524288 in
private def p32316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x390e52a8a7f130e37a45044e179b5a2cba6f1c0951c2e37d46f182369c8319ac08849bf937e26b44d489d1135602b4028813508ea02e47174e3f80ba000c0884e3d8c9638ee3bf86b69c1b2b5c159806f0c0617f452a838d01420c940e381bf14122ba4519813508ea061c7064e399c620272717ce2f013938de3bc866a9c6b27ec1cd8a0c9c6729bc1cd8afe9c6319ac3bc86589c5f196c6d18110812b08a404a46bb8c6a1aea716c00707dd38ae036806f1461267e05880a9133d38a60ce8de695071df433340958c121814581829d046e071c0e181bf0372378c03782b3012a29fc4ff8a2d149a2a5c056847513ba383409a8133150608c44bd49dd83060614044804113b9025611b8b031bc60acc03781b90386071c04a8a5514122ba423a8de9046a261a706c0511c1d37a60288029014e04cc41ac05d063f02746f4863c812b08dc5818de303be06e40df81c3038e1824302829d0c0617f4139831f012a180c2fe838d0616383204ac6010bfe025405680b1106a29ac6f98a669c1b0acc03786010bfe383451589fb14de02e40288475106a027453386591b5a18bc531866b097e0462706c2b300de383435a86270caa0e6c5068aff00a211d404e4e0d85660afa6f1c1b9037e070c0e386030bfa2af45188a0515a22944156806d0172014423a80ad013a1964317866b1c462b041c681350616044241ac2b300de18042ff846f0aee20d412e86a70c56195c04e80ad145613ac5374a8b951625ec1ff8a8e9607180c2ff8e24846f182430286030bfe08dc6f18e0d16060a74712c1eb04dd2c0e30185fd071a38347118b03037229cc6f18a9b06160c945148051026a389408886670c4e18f411689a70052029c02e4e25817206fc5244e238c0617f418fc31f0719383655c8e2315da389411b8e0d050e2b4c157806f00a6180c2fe81c716923794713c09d0cb218bc34f8e1e9c4b388c57681b914e6180c2fe80a7134e070c1c685df0baa090c1974e239bc62a6c55c81dd046e182430286030bfe0aec14e826f002e06fc524806d1c46388405680a914e6365c4d34e239bca071c5a44e218552014c30185fd013a1964317838d0d3e0c2c10a4de39c1a08dc30185fd05160a445698aed00de0a9c0e381c303722d245148a731bca0144056809d0cb218bc34f8de31572387e6f58e1d86160e326f1c1b914e6383411b829115da180c2fe839b1bc60e32700ce010d3538663be869a9c1b274c11b8e17037229cc050806b0c12181470c8ad30546071c0e181bf169228a452481871c1a04cc70e4e0d80a23794706809d055e088c55c4e1d8472269a70dc77f0cf938664e982371c2e06e453980a100d609c430186010bfe0a0c1378a9b003e00bc0df8a49030e01ec32486270cf6071c0e18427169228a459f80b909d605b270bc6090c0a180c2ff82a1054a38560f2826e846f06e411b4e118efa1bc26fcc46700aa1c1e04e86550c4e1c5423c46818cfa0c863bf8656846f08dc5818df91bea2b4c0378a73038e070c0df8b49145229246f2813513ea02e419080a1014e02bc4e989a7168a00e404684290882113c59f8b2309d60ea40b684110d021d94383432180a201bc30185ff0bfa383404e824f04a2235a11bcdf515a6180c2fe81b914e63844576838d06160c8418f8a29157201440f082af046e090c10a8a9b134e1a6c01480a70266384e313863d00b938466fa8ad31bf209cc54d827513a6010c539823d134e38440c180889c23013c05682a700de071c0e18b49145237940998e0f813a383632a86271c171a440e74e098cda381e3b286a09c0b044402e8e038cce38063be863c9bff1a4c6fec77f0cc137ee01c8d969bf317f44214df78f061db26fac6030bfe09aa6f9c441084537c61728033040537be31a86a28eb71e043ad4ded8d46027431a865c9bd7078410a4de98efa19524fac183030a061c4fa89d31bcf01040444de58c0217fc238846d166636b459f4de3863e2c0a6f0c5ff0bfa16a26ebcdd70d9d07b60f681ef0bcd377e090832e9bbb05a40c646bf8f021afa6ecc5eb1bb1376e2f783e90981376616683028d931e0c3644dd78f061af26eac5e9059e03dc1814dd3891212aa18cc10f06311dc63b885c88e631a24391c77b0e4519de39887830d0d18e631c86768c7718ec39884ec9ba313bc1a78dcf8e6e1d0c36b4dcd8e3e372e3c187309b931724399877b0ee1371e260871f0e571e0c3954dc581ba12aa6e1c60306c60d9416d82689b830ba436286390e4e12aa6dfc6890d831dec3604dbd8b56185a6ddc01b003a15826dcc487095136de00a801d07b536d66d48db383ca09a26d8c50f03b136be1dc841e9b5b0ee42134dab857e1a6c3be86b486cf180c1b683669b53180c1b34da782aa01a26d2c6f71b471d943364da186d60b3c18041e783ce07a42f34d9f82c2139a6cec50f08bd366e4ab85f512593666232847c9b2f057c0344d9582ae139a0a3c1471b2702fc0814d918a1e118a6c7c5fd0bfe180c46b4d8d8efa1c526c5c53f0c2d36264cd84eb134536161d98d849b0f0ec41fa4d858876107a6c1c59b0bba17446c0c51706ea185a6bfc5170c2d35f60f582669af710342be47478f021d1a6bcc5dd0ba2166c6bbc50f0c2d35d620684f29ae7126424d80209ae30b2c1bd834c9adf07ac1104d6d891613b26b5c3e90809) (ReplayFast.packedGroup 6 0x13c30086031cbe03044e0818100d6060c04e846d08d211c44e28b0c9d472b6418a8a088643004c04e83210c511aae39f86aa9d43070c1954e158bfe180c53f8e1515790a0e0f282828ddb1de437646fb8dc61bea74fc5ff0c060a1c1354e4b9c96027274ec65701391a061a5809d0d0205aa6c6c09d08fe363432a4661804e013c053818500be19840704e9b814e06d45274e99957a0d2c56c42838bfe180c141826c9d1304bc7444e95809e027c74a4e97814e027c52a8a4d1caa26b274ac07b00be3a4e367864c9d2302e40884e8f8696096a746c6090c0a17fc3018e8b84de0a8a328c65d0ca20274234846d08e2271453346d18f021b42744c13913f53a1e38e86e30ca53a163558e838e7e194272ac2911ca93a0635580130e7e18ca73fc65d013939f651b81bd14211c863c087209cf70b1c1744e79858e0d3a73bc5a91629363e1378ac2915322a46c74e7584520a72739c0530bfe180c6f582151c1a28c2738c69f042922a61bd85fd0bfe22a2737c4810b7d39b61178e1e9cd70b1c1734e6983ca09b2733c5fd0bfe2592732c0391cc704ac0344e5f8c02180c72f4e618c02180c0128027138227a472fc0c1032e0602330c6610efe18fa72eca310aee290a6c4cd8912e538b60e1832e9c430a9c1548a9c9c3f17f42ff85a9057918be238846d0c5d38766f082bb05791a963be86a49bc704cc02e4b278c0217fc5668dad1595271630085ff08462cac214802500f9267e3bc869e92671a54367c7790c811a6e30085ff08de11cc317cab11b5a2aba192c051013a38c408c42bd812a08dc30085ff0c5e070c15e83251562280c6d68aaf1bc6167c54e869b0372293a34dc06f08e63982192c1c3012a378c11f83248c4f1e0c367459f8c0618042ff8e26864b0af411b862f055a18042ff8249064a36b4548899b03ba02a42cf82bf00a6180c2fe86b50c4e1a6c70e459f84e209cc6fa8acc864b092415e82370c5e0ab4302832515222a3c4cf84730ada16fc4bd8a8f00a618044df8d8513622a2c7164325846e18bc0e182bd1c3e014c156809503ba0c944cd8b27015200a410b869b0c4e18f402e81330372299a192c1dd046e18bc0e182bd1c3e24cc30283250ada16fc23b8b2b00d6167a192c62f133e07740298237055a085c34d86270c7a0c944cb802900ba04cc0dc8a62933f02a4051899f137e25a2192c23708e61a6c31386490c5e18042ff89c5064a26fc6c289690846264c0358279006238824e2c69b0c4e192431e80290c6a017420083ff026627140dc8a6a938b18042ff89bf1b0a2714211806b04f23886214807e9c3f014c1568601143a27fc4b78a1903ba02a4239856d042e18d420083ff1442361450a4933812a175431782bd0c0617f41c685df03860cbc49981b91c3d24ce11b86030bfe39744998acd156209bc0dc81db14ce071c0df80ad1676290c23a806d1c4124ce11b85ff0c0236b430185dd0baa071c21384d5003e09bc4998a9c9cbb180c30085ff143a2814713c26f003e109a499cacb15a215b425f8932965718042ff8dad084627242208b2a9c3f01bc15e81c3046e18bc15680950c0217fc70f8ab11406293c6d68e5f08e62aba70fc62f049218ac11f806f057a08dc15686010bfe387c1398a911b5a2a3c2398e268c5702b40548976857b399472e8e6303c208dc2bb805300e218bc15686030bfa0e341858deb0d3a18ac35382bd04b9399611b8e631cba11bc0388e270c5d387e0f080531c3d389e02982ad0c0617f47134e639cca398c11b846f00e218bc1568e671bea06e45288e690492260a734cde9047e29ea733ce631cba014c11b846f00e218bc15686090c0a09c4733829d047a260c0548e449ccf398c72e823708de01c431786030bfe09bc0dc81db1c4202b4054824912ed39967318e5d046e11bc03881c30c5e180c2ff8e65140a09bc0dc81db13f602b47104e6580e20ab42bb81e1049208fc4b789ff015209cc71dc25d0d4e38ec15f4e63838602546f14da78076369a72ec1c3012a378c11b80950c5e070c72e8a9d0aee182430285ff0bfa08fc14e8a7704e62102730c2ad1cbf092411f897f1bd229da72eca0300a211bc03882ad0c0617fc13582710372293c0568e44964f2ac42b68b269cb71dfc325459f846e15b4317859f064a26fc4e480a31c41396630085ff145e290c2b68dad147d387e30185fd04ba1a9c315869d1c3d395e2b28df78b9237dc3a24e1d9c3a085272ac0430111394e3bf86a69ca300e40344e4f830e393604e807d1c9719543be86489c93028c13c82be9c8f00e40444e2d804a18d403082170c7a004431386f107dd18de37d809d0c6e197a31ac69b0d46189c31a863d0df238b2721c659013938b671680609c6b1de437a4e338d461cfc37c4e0d83b609ba6f9c1e1042d18be0e1862e937f18042ff8df28c5f18bc0498237137e025454f82b7037238346f1c6030bfa177c2ea832f071918be11b89bf012a2a7c15b8053038606fc0dc8a09146601b404e86590c5e1a7c6f183111c1a2b5a711c3a507e9383611f82491c85378e02986030bfe08546f581db04de2af24dfc6010bfe11bc2398ae31b5a2b7a192c6050b7d025611b8de3012a06e430185fd1c460e341858325038e06fc4df8e0d137526fe159806f137e09d40518e331c6a11d40288e45813a195431386b5057d)) (q (ReplayFast.packedGroup 6 0x17415482af056e00a470a8e9f13b118be09980a704a238fc15482af14663a7c518437d8c12181c0e58251035e060c09980a7021a013c30085ff145e01b405c8e910cce19b4335877d0eca1de431e865b0cfe05ac0b6837d156236b421189bf088a2abc55a8aab080200ac02f437d80da177c2ea84eb156e071c1998aa711520df4207809c84a318042ff8603037e07040da8651104a18bc1288e9b154e2adc5278a4d15162a746fa826f04e2006c00f8181084e060c5588071072a2a7c7578e9f0eca26cc327807a84a320940da81c1037a17f42ff8b030de2192c75a82508c97181c30085d50bfe1774037806b00e226dc5668b271b5a26fc25f84d50a9a1e82128cb030c5e20940da81bf009e09445618a51014e04cc547809d0cb2192c3bc80031c812a3e58185fd0bfe0ae44ecc5a915a5192e41281b51606294409980a7009e384a128c825036a06fc0de804f0c02180c3258251026e3a240998a5914b62b044ec82b1004a030404e81810caa060c3be864900f609d454842518c9618bc41281bf009e09440018e6102220ac471c42518c9618bc412804f0c02180c128818101663812325c1b500ae029c315809f151e2952128c1b500ae094475981bf04a20acc0c181b5009e027432a8e0d0efa192c3488275039e2952159c2b1054e2b62128c183037e013c2fe85ff04a22a3c706809d05620acc73b4e0d8c5e20940da804f0caa19643be87790d2219ac08880b5039e2b064d68e5f13b12a3e73381b5014e02ac53589ad137e2a3c53342518306399c027809f0c96094441a464b813e1bc43178825037e013c03d864d0c961de43bf866b0cae045c04e84bd097e0ac41fc8b0a8de306d40e081bf162629bc1c8839515fe08ac574462f904a19440da81c1037e18042ff830b0c5e2adc5898a6f16060c3c5688aff00de0ac41128a971bd21bc47068b3a8de317f42ff846f0b522d22317c651036a06fc02786010bfe180c3788e9b154e293c3178a4d15162a746fa826f04e2006c00f8181084e060c558807115821dfc325807b13663a7c6f1c395153d2b0632b837f01392a2e3288a4d0c5e20940da8a4f026606fc5538e9b009e01bc1588834949b009401389b31cbe277a317c6010bfe18ba378c5fd0bfe3ad441281b5037e013c54586f10efa18f452680291582378c52d4ac1949a00a454586f10efa18f45818825036a013c5608a511bc7029c6f14ac195161bd43bc8659104a06d4027805700de0ac4560809d014e18ac548c22b14a92a3e2bb85b514e5293654586f50ef219640da81bf009e2a3c19a82251d7a2a1c526806f05622a42547ca8b0dea1de432c8b03104a06d40df8a8f1d5601bc5608a869d570c2c0f14ac1809e0c3c1588a591523029c04e4a8f95860c3c5604a8b861620947558eb91516078e0f182209517013c02b86010bfe2a446d68427151e0e941d984bf15160fb275ecb031582089453d4eb9904a06fc1858eab1d760c3c5818eb904662b0275dc6010bfe38345864eb980de20940da830f056237a41198a589d572c0c4128e67036a06fc0388eab0aee2b0c528830f05722b041128de914f53aae1858eab0bfa17fc11085a903c62a6a755c071160620940da81bf0bfa17fc2d48b1514e62b4c1588de89c1b109c00f822093ab0ffc1f74825837a06fc5088651140606d44fd8391072a28341158a088ca306d40e081bf037a013c4ea865113f6284451280a7056a3a9c4128eab013a19643bc869f0bfe180c6f582151c1a2812412c1bd037e194450881b513f60e545044651836a015c41286511d67029c3158a548ca327540da81c1037a013c30086031d660ad471f8e89026627645378e5f018226b40c0806b03063adc351873f0ca13ade2ff86031bd608547068a509c7f013c71f873f0d46085400680051c0920964ea81b50382013c2ff86031d660ad475b882514de04cc71f873f0d4637ac10a8e0d15a138fe02786450cde38fa75bceb3056a27540da804f014e027c4d68e5f1d3e2764528812f016a37ac7048110904b3acc15a89d5009e17f42ff88250eca196c35082150016027475ac5a908ea3792412c9d5037a06fc2ef85d504220ccc73381b51d5e0b042fe8603110237d4412825514a13ace4ea81bf036a013c7308a5b014e04cc02e86430eca3aba758c6010bfa225a757c6970cda013c30086030266044405981811d5b060c0e746dd8cb61d9436e4ea594a20a0c52649d59d4a06d40df81bd13f628444ea83951d4527560de81c1144a3a9c0df8a11056a06d44fd80a71cce013c30085ff0c063aac04e86550efa192475689a9004a3abc74489d5018206040c1807d00f610a413884231bea2874502842d0aee28842da8a289d5f06f475689a9004a07045128ea7037e284415a81b513f6029c0278eab1069384e70986549d5b06f40e08a251d4e06fc50882b5036a27ec053804f1d56027432a877d0c7a397c4ea802702720172755c06f00d62814754ce9f13513a9e30085ff08da11c450e8dad14313a960da81bf009e18042ff8603062a398452d80a70266017431e863f0efa1dfc32a86670c963a9404d82a9055e2b645618df51d3e09bc13889c1003601ec0c181809d4b06fc0da8a5b0266029c0e08b13009e18042ff8ea513d202d408984bf161636b4586807108da0272752c1bf036a296c05381c11626) (ReplayFast.packedGroup 6 0x15b46f94683809e293c5318a5f0ccf15b44ea4633862e008c0db86070a9a17fc30081c308ea013c036809d0392108c2148dad0caa1df438a85fd0c0618cc1a588ca8c672c44585840108f1072630085fd0bfe07241cc840f1619072630085ff0c06072452d4313804606dc0e1831704a218042ff8603014e02a404f80ab1456296c5378a7314aa26b45358e9f137e29440e4ca67069615dc27588c080470c5c0118251009e17fc30189f71406289403683131d4e0724502826f003e378451482b70c660ebc054809f1d522822319c56d07ea28621d7cded042d072601185fd0bfe07240118a03055e0c5c5128ea704a227dc30085fd0bfe0ebc50e840f89d615dc4a143af8626013c30085ff1b5a109c50c83a5076615b450a83ff07de1be439f86a3042d0c5e01181c5038e28440dd831713f50eb6232809c862f0e445068395048a2822189c5ff0c06076c0f0826f140907262d48a2880cb1b7404e402380ca09440e48059004628dc0dc8a2a80b306ec0e38a5a8047043403281c9081e199c2ef85d50bfe180c02c83330f26008c15482af0de23a8a011ca77017201b402786010bfa17fc1898b11015611a404e86570cb21dfc3bc86290cfa1c0c34f82170b522c542b68b0b1b5a2c34275816d0306388c02780130822008c012842901162702189ca5b0f260c445788317062629dc05c804f075e085c351873f0df218cc586846d09d60eb2319c6010bfe36b42138b0b074a12fc23883f0875f181c2e685fd0bfe17742d48b150ada2c2c6c381610a9607646cf834701fa12ea1d6c06d009e19743198683013a05b40548183151e0e8c00986e5075a0ebc3b7c7810ede17223c9ca770172013c30085fd0bfe1e4c10a86a30e7e19bc08c84bf161636b458684eb112d1e4e2ff860305520abc56c86f1958619b6160826a80b3199c03285fd0c0606e41c6830b00b20aa41578a5514a218ae1608df480b3013c05c866d14ce13ac236806d00ae3adc351873f0cba18cc3378683013a3a4408c816d0c56016425e84bf0306298c74b81dd07e60e94009466d8c0217fc3018dad084e298c00f84bf04de0464528866d055e381c6f5440f962606e453741c98cce019408682510c12177c2ea85fd0c0a17fc3018379056a0c541998eb111521bc43c9840f03921e8457480a91c7e04bc4f88881069605a456887f104de09ac0ce81e505491e8618a85fd0c06220403682b5009e17fc301834b02d22b44137826b1d3e076c13889d1042a027c012807b1d061a8a207c315056a06ec05c806d009e18042fe840f14c61e8453585410a7612f408c866d0eca1a8475b47a18376013c05584670f41103e0dd806d009e18042fe85ff1b5a132c533853b081e150453580ab0f43027432c87790d3e3ada3c9ca47037628aa378c8a9062a3ac415a86f104a2013c2fe8793113a12fc28e8a3f0f42027432c87790d3e39ca44ec5fd0f26146c0868251009e18042ea85ff0bba224c26a8dad148611b43d0809d064a196400687791ce11e862ff86011b5a0944054809f015628cc4d58a451d3e39742da8a488de30de408682510a36072475885fd0de205a43f881d311391bc62fe86031101199e032810d04a218042ef85d50bfa17fc30185dd145e293c0dc81bb06662a9c55b862f09d62ac46d68427155e135400f84bf04de2a741a588be8c5f18042fe86031d620dec462437d809e1e8218fc0b900da1bc40b540658266029c0868251009e17f4301837d06160e343178315146e01b44ec8a4d14ee2a2c588866700460094014802b13822a1c583808b1caa11147518b0d0552119418f80648ccf094451b80b900da04cc053804f0c0217fc02f863d0efa1894333801302260e9425e8427161a0eac1f98b0a951729341288a37017201b409980a7009e18042ff8a8f00be18f43be862500260e942138a8b16192a3e0118025005627045478b069517094451b806d014e013c02f863d0c821df43bc86250d2a004c0e783a915222c1a53bc5ff0c06076c0f08d8e949b072c0868251039218042fe8a4d16222a2c58383ff1616132c53b4a4d880229342658b0a9517094451b80b9039604340e48133014e013c54581130cce1df434881cf152306140c389e913820104547c44f01152a2e30085fd097a29de2a0853a93b3094430185fd06160e3418a8a370172072c08681c90266029c02786010306073c34a87790c8219ac4ec8113097a14ec526854116212936200840316162c1c4efc3b107e5276609980a7104b013c03246f18cfa1dfc34981ce8c5f180c2fe837d06160e3409981cb04a218243038aa7061e0dec55187c10c5e192e0ad81ac8c5f094451785fd0c061fe40c2815b13bd0df609980a704a2013c1be862f145e01b474886670cda1df43b2863d0cb6192c04e86f114ee1e86014805c8de3029c027805d004600944d98e5501122a7c1458e208d370094378464b8bfa17fc34d85a9157118be3178133014e09442fe85ff1c7e0adc2d48a488c5f19443178133014e013c74886670efa18f432589bb004a0172328c133014e0aa471f464b809e04cc74886670efa18f405385fd0bfe192c71f805d056e00a42d486508de3061c03d465195a60a0c54d464b8266029c1578e3e86fb0df43048607039609440d7862f809e04cc3178e910cce1df431e8133014e013c2fe85ff1c7e))) (q (q (ReplayFast.packedGroup 6 0x1bc62ef85d50de11c0e2ff86030cda2b3212fc2470046260c1a5825e8df317f43f846f59c9601fa12fc0230bfe180c4bf896f04be269a378c24306551b9658880af14b51a7e34f82b1055e2a9a34fc69f15851b76123898e8d6b2ac41868af88ccb1d9433246a7809e20d234fc2b515391a6e708863c8d070cac317467d8ede1d4a2eec6010bfa180c2ee466b855e37aa159c187056519563bf87028c83013c04e86550efa18f40308005075d1496214847a881f02747188112862f18042ff842684bf0c542bb887c84a3100c23c41c980da072211bc3151c7d072605c83150649026611b8b1480b7009403f4059845e16fa011c25100b202a404f80ab004628cc4d58a45137e16d4207402384be18042fe8603118a1a6c0dc802300b202a4055805b06962c4458185bd1d31016e01181c916062b2c1fc802300b22c0c34d81bb15a206dc50280b904be026402786010bfa12f4292873b11ca1de402d866b0225097e0e480590152027c0558b2b04be2cdc2de8ae284bf1a6c2758059015606ec5a080a90b7a2ba20e4c69b037606e40db80590156027c0118b030c0217f43018de10392097c18b85dd8696231218bc5dd0baa0f9426a86010bfe2c4c5088b151622270425f89bf0cfa249212fc5dd0baa0f9426a86010bfa281456884bf125107262ee869b037617540db83e509aa06e402c80ab013e02a40118b030d3e1a0c18b834b03921904275825f15d107260e489d1137e2d020e4c5fd0c060722320c6411675097e0118b0300b2027c055869b03761a7c0dc8317069606dc34180b91bc2025c1288e2b075613ac5a4857704be088c54b431796262c444e084eb062d1a0e34189a9137e288234fcad1136e2b3c27589bf15991a6e02c80a9014e008c1178a5484bf013c01481df1d02097a32fc65f01390c4e1a585fd0bfe180c1894683944a13ac50e467d8aee2c32333c09d0caa1df431e80608cb312e40a584e68caf013c099811280b3008c11780588c83177428d85d507ca135430085fd0c06231445f84eb097e2872207c0231606094418fce671cba2922159c6010bfa13ac40440958d9e1c6202cc0230bfa17fc02c82b315b216a404a42b380462c0c02c8abd04a228cc1a586010bfa17fc30182b315be36b45718de115da0c4e2bb88d68567094402c8a3300462c0c55e834b056629541c8823315ad0ace1f285d50bfa180c2ee81b70376282426a8ae9039312fc45f40598bfa17fc2d4825100460c4c04a8b0305660e5c5818e2b0c0217f42ff805914b628dc58a8ac3162606dc50880b9081e072430085ff161a3aec6d6830b161612fc192431380462c0c30486050626378404a82b31cea0c7c099839516260714508431f839609440118b031c56182430386410cae0c7c0e28073004a06bc32c8275072a28dc5088a4d030e3a5232cc02316060e545614641809e00a402e86410ef21ae415f839504e62b0a18fc0231606094432b81c50cb227fc5438a2d1362277453d834b063d196611480228caf08a454b46338caa027218bc9bf16190c4e2fe85ff1d6a09440118b031c56013c70f82b306260e541cd822515e10ace15982ab15850c4e7228395158609cc54340238bfa17fc2d48022839318042ff846d08e22c346d68b0a8047008c0e181c904b7096c15b82b9154d096e55c82b5162907261898023036e070c18b8251009e18042ff860303922ae45248a73162a2d246f2806d013a19643bc869f04b62b4c137801f03b6109c59f84eb042a0c2c317425b84a22924036804f1bca027432b877f0d4e19f430085ff0696078412d827113ea05ac0b7800309d62cfc6d68423084e2ccc21483b31c9e2c8c4e983ff137e37e45a241c98626008c0e1831704a218042ff81c9156e2c4c523863315a20d2c333846f08e6385c59d46678c662b440f08251148e01b402786010bfe027432b86590efe1de435386f504be15dc59d8dad084e2cbc1d283b30ada275458f463384a2291c036804f0c0217fc301826f003e076c2138b3b08de0ebc2b683f5165d07261898023036e070c02784750cce0724341806d013a19643bc86f50c661a6c5278de3154d1a6e34d81c3036e17fc30181db03ba29dc1378e15072a294234dc475009e01b404e86590ef21a7c32a877d0d6a070c0db821506161b7434d8a6709d618ba36ec5ff0c062b0c56c826b04e20afa34dc3950c5e13ac57146838046070c0db82510d05072601181c3036e199c12881c90d0728dc51583951465199e23a831304a2013c30085ff0cce399c51786831c5628c472e809d0aee36b421386591cb228fc1d283b30ef228ec37a89d48d07094402785ff0c0609bc74f801f03b626ac03583af0ada0fd451f466788ea0c4c01181b7009e17fc301806d013a195432c865b0efa1de43b2863d0dea1a7c39e81c90c66199c5278a6714a23a94275826f06fa149400d8eb7025612f418581288ccf11d4189804f00da027432c87790dea0724319865b0eca1cf432a877d0c9217fc301852109d62b341358e9f04e21a6c4e54633809e18042ff86030816109c00f83a5076609bc5638a9d0cce2c9a0e4c4750626013c036809d0cb21de434f86f50caa1df43248023036e070c30085ff039236b4211842708520e9431983b308ee26fc34186e50dba27240c389c48dcb01b455589b30056061c03e46dd809e) (ReplayFast.packedGroup 6 0x22a6188870281c301ec070889d8cc6193244bc5910b19220649981ce90fb0b1c1a64845886201f2413c1131b46004a404c5b70c2d1fae1d883da8f43007c1ee47938db217221e3c3c701c51e0e28986168f03079c107477f8c621af23bec45301191dee2fa861c853f165414e429b853e184c14d429780860a5c0d1c1a301111de600d80c70606083a3bbc72f0e751dd636788248ee7113c046477187620f7a3b5c76b0c891db6701805c8ed71aec15f43b5876e0ed42f3445780860a6422b808c8cbb0a6432e47698bea14b430e465b854e09cc0ef865a8ecf13441fc433182661c0a194c3290bb60cc21d7c053075d18d602a86348ecb01bc74742518156094223fc46908fd072615a81c88cc302dc33047498a2e36c202dc06b00b50186027806080bb013c02e4063809e018a02fc04f00bd0856029821480ff01ac03f425d80de09720b6c06d02d905c6036817087df01541f7407b80d601ea209c07108250fb602a83ec87e301541f8416f80da05ba10cc05304310876029821c8437014c10d411980a20462089c051022504560288114822f014408b441180e2104203ec06b00f910560388414862717f418947438ef61dc2366c77b0d9919d63bd86748e031dec3a4462d8ef218b2331c7790cc518ce3be86328c4b1df431246e98efa1c02373c6e90dcd1b6637486d88d8f1ba436346b38dd21aca347c6e90d1d19e637486788e6f1d0c39b472f8e861cba393c7430e4d1c463a187108dff1d0c37f468d8e861a323afc76b0ebd1d563b587548e1f1dac387474b8ed61d2a318c7830c611d663c187588ea31e0c3a846e38dc61da23a0c6e30e811c76371871c8ddf1b8c377473f8e7e1d9a39ec7650e791a5e3b286968c531dfc31446eb8efe1baa34cc77f0d3117263bb85c88e771dd42e447098ee61722318c76d0b91004e31880128c5b18b400946298c52004a312c625002519ae029866a8e0702e4088c05102211be61b58dd4860b17ac18243078bd60c1a2c4c5ff0b11188e2fe86228c3f17f430f43638c060d8a30ec5fd0c3918862fe862089fb180427e458d8bfe163227fc60109fd1406300850089f7180427d44bb8bd212ea2c5c5ff0b15163e2ff858e8b0f17fc2c343038bd60c0a184c5eb06110c062f5830086d3180c1b443658c060d921b0c60306c1140e30085028deb17ac6d046f187720fca372c03f1b2d008e01189968dbf008c4c946dd8046262a35ac023130d1ac601189828d47008c4bf469f804625ea341c02312dd19ee01189728cdb008c4c7465d852e185a32dc06f1c7505ae03680b7030a05aa317c55d004118ae2c986168c0b1b0c0d5c76b0d6106a60d58615035117362e68187030a2f8a2e6cc150312314a28ec59b08b10eb602983151d21019628e806507050c7e2a581d88627169c31142b38e7e1b7a141c0a9026e38fa12fc25f191a0c3c684425f862a0c3464a415d8dc61c220a6c77d0cf502660a681b502ba026412f8a5b15e20e6c56c425f8132057412f8395071e296212fca5507222b5a12dc06b014609e4017807a82bb053404c82490046263c0da825a81330264733822d01322c0c011899b130616cc2bb89a6813305340da814d037a097c0b38e670046057473e898f161a2a9c1218af1062218ac0388aa70d3e2b0c6f585770d46026439f85b50cba2c4437283ac82bb05340de85df0baa0ccc123815c84bf01440298a0282bb399c0de80230c0217f44bf899b12ee25bc02982b500e20c542d989a708de15dc4c18df505063a7c138897b12d2028401786f5081a225a0a6c023029a057411a897282bb053401182b3029a08d40ae814d160606ec12f415d829a057401182b3846a263a0aec14d02ba08d412dc023063e261a0aec14d0046096c0a6802302ba37840a6822d1606008c4d383131305096e116898e82bb08b44cd414d829a096c51b8a3302ba0e3c51a415d804609244b9414d82ba2c3415981bb0046263c55386090b9a18042ef85d5162613ac11e832b15e209046d38a87060227a4172884506220cec508814d0f6d177601f80688567057412d8a5b15b2008c4c7824907362bc211ec0230492263a0aec6050376096c011815d13362b8c124838f15f10576302825b0046057411e89a304920e3c57f423d8bbe175411e425f8046260c6c485dc82bb2ba415984eb02ba097a11ec4eb0c5e06dc199415d804617fc301898702ba08f432d801700723a34136465b804601a44c342b385662af2302c25b00460e6452a8977071e092452c421780a6085a18fc023072a25da159c34b0c0206ec01186090c0a180c4c38ae909d6097c11e829d14fe209c13b8dfb1375027632d809c84bf177c2ea868284b717fc301825b1bc219b418f425b84b6008c36e425b8bbe175412d8ab104be0ccc50e83150e0617f4301834b1101097e12d80231336182430381b70de2299c12f834b159a3a7c4e581af0486061c35a86f884bf008c4cd85fd0c06220412186b484b716cc12d86090c0e177c2ea82b306661cec0dd825f05063a7c0d7824700da008c30085ff12fe25bc4d3897712f625a4029831508de00bc0c380a10fda393c20687ea84bf177c2ea82b3066616cc12f473b8bbe17541598333048e008c30085fd12fe25bc6c48315112d0ace0db81c5048e008c30486071b12268c4bb85dd13063a7c0d782b312d1)) (q (ReplayFast.packedGroup 6 0x117a75cc45110113ade0c580a100f93ad6016818901c53ace331867e91af062c46b489d805a028444e4eb18a263abe24a84ba971f2e2c5c783fd17193aae25e84e29d530ff45be4ea78a8a2022328c3150ca13a9613c807e9d47077410a4e9f84aa35c274dc7290d8e0bba74ccb6718c610046324e9781520aa4319840f0c7a000c02e4e959652100c58b4e9183fa0bbc747cc4d0ad11ade34c86b699cb166430b4bc9979210bc5ae4ce199c210046724e8991020df2741c4b907bd35fe2f58d7e846f0ad411b4e81804a20d2659c3ff1a9922760c5889c980b30146598189182530160c58185180917062e385c1098139f620d85869cef0c5415a8a969ceb166c0438462875f07741d74b7f82b612e42734b61875610425a7c2450b7d2d365a68b631696061c5b04b4d969a2d3c0c48b7e969b062c0c28b4c9ce707f42b4489d80fa22740714e7198ee2ed24ecc5511bb6158c3a3872c800b004400289d89ccf15442b14c778802100c6a449cb874e272a618c6eb07a52d7e09a8b5e96eb04b45ba4c2d985a04fc0998139186130b663b8c4b026e30b263bc12f027a31da730c21d1c12046272ec4b70c2d2a2e1ba8a8a9cb30dac30b4d7f86e635fa72bc50b0c2d395606d8e411c9f2cdc73d47778bde1ddc6ed4e4181b629fa37bc6430dee10041f6800700bd0ebe15483ae8c6b18d410b4e3f8bc217940fa4e3b85aa38e61b683629c630774715c2b7042d388e1d9841e9c4317dc30f4e1f8112023470bc36f1afd0e0e15c83829c2b02e408c4e1380a239fa706c1950111382e1e085e69c0f0f042104e0583a63752700c75f0af137ee3af87349bf31d6435e4df589de19de33b818e9be712546f6c5f90bcd0bae1e784af0e4a1ca43a586c70ace17141754deb879e37962a985629bc717e46d34dd58a2215326d8c3411521369e24e84fb14d613526d0c3cd0ac5363e1e78a5a9b1315442b184331ad31c443a6470b8aa61c2c2bc4d6585a603ac1834d638aa61d143ac85789a8b0dd42cd80870541349e02280909a2b2e6c68283ff1a0d33fe67e8d090aee343a676c5530aca297e52f874e995f0c3c6764c9d86f2187a648c7010da52fe6369834e97e732445fc842b17e53246216842f1945323639d8c5d8e4e12a262dc7270e75316628b845e987b312c61e818717b5314e2b28c4d8e961b0a61fc2c501ae0ba2610c2c505d13056622818717a5303e2a985649803154c12a857a9693103427643198be60c625a2c255081a349c648831519fd2d062a98255167f10342bf4b3b85d22cde36387289667122c6ba4b2f8a361882595c75f0da92c9e3a5856296271274299850296232c4c5888c4d0312303a591c6d10d952c4e5898cae963f12742804b158b4e16fa589cc3f03163002588c185030e2f7231bc63707d92c362fa8620961701140464aff83e207cc2f34af98bce07cc6d44af1811a0dd40454aed88de0eac2b683f095d302e42074ae399ba061c65f4adf856a390a101c1dd04052b66079830895af0104569c2870119110e28784430c2d2b460f28266959f00f40344acd893a28aa565c5530acd2b1e216842b17bd2b0e391875c9583316c62e857718b127264e483ec8b1f163c2c9841e957b0ef41fa465b8aee196a55cc025085a01f255bc4eb08212ad604a847a95633a4c03d4aaf81520172555c0b501722f3a229c4530b320232553c6290c7d103e028840e953f012c0104a9d854e077c139825c9537132c1fc4a979c72045a548c2cd06e60c0a547c35f04cd0a5614a808c9517145c04381b2950f15442b24a7f890e12aa53dc7510e8929de2a88e5694e703bc1814a6f8a1a185a085c49d09f904160858015020929ae1dc83f48e17158c380875c87c71c2c21b43d987b200641f14a67808a298e22283b307b5297e36382e694b71c843a3856314b3170c2544a55892e12ea528c5b10b0d293e0bd81b0949b17e426a4a498bf20cb2523c2cd060929163ac86ac947f375c73d4a3b8bf204841964a3584c60d9a519c7230da528be284841b09f528b62858a2a8e171d643854a2b82f613f2514c7230955289624b84fa94430db430b4a1d8396153250cc0fd060d285606e819094231acc13f435586aa185a506c6270d0d28261318588940b098c1b049c1858e0d424dfc07100de280a12fc9c104be26fc68a4a038aa615fa4ffc48909e527ee309861508b127de28485008cfb19f42b849f5808a022a4f8c34b070527a62118427076636424eec0ab013e02a461049d987de275634d806093a72a0c32449d18a2206ca4e5c02b07fe0fbc4e4c69b00bd271601c808a9383097c64e49bf862a0c446a249bb8b3611824dbc5f50c3d26ce1878110918b01ec46281ce93630c5408849ad893a141429384fa8c5f157c31749ab935611a42388d62935735a42338d64935315842f349a78b5e185a4d1c5150c2d266e1de83bb0bcd1a0603782b10d01265e1b983009327143c22c498f862a0eb4704821493171e4c1a6466b862a19aa3bec2950ef9261e2688128930707741be8e01042925fe166830092f717d4296862092ef0094201843100be25ce749807c92df164c2c649698b22185a4a1ca831c1524ce2c885a70b1519ae05a81110cde37bc33545bb8b76185a494c09f004a0172492c3a707d923962cb861691af073c03e88c59cb61a4a460c3b507bd) (ReplayFast.packedGroup 6 0xb1461085050d7a1b14318868d1e59207e2058f3b10b2207c435886f07a201e42a884370e1a1c042b14f3b881621b442d83d1104201e479b4f398c3a16742bc4f37886e35a46f24f3588ee16742df4f0d80860242508c92114223c24786881c9e13142c1b78f089e1b3c344b24e0b877e382a786cf35081621dc48480791e1a257a78dcf1b05d13cd643388428e27037421b870d0e261c8c34784ad1e5b2854242816709f93c360fe83d11e193c6e79386c49e2b0cdc44f4f0f89fa3c1e2e886169423219c7838f0f1e2a28444ab8505103a0dbc0bd81b1035e075c0834a1190ce0934205890912ca21dc421895f03fa01e45088a029e0f006c1344f018086022a433c36d10ce3c1c78089209e0f0db478388671e363c044b24f1b86da3c6c7968f0187123c02799cc4d05d93cc606e894f113615642f882c5066e308436186bd0ebe18c42bc84870b3a366c30e4f2d86da21dc7968f2f81ba2072796c90912be0f447968eef1e531d343a786c70e4e3ca41764f2d83ee3cae160829c9e53171c2564f278e4e12ba786ceef1ad210da433cf0d1242219c48943c187821582786c24d1e36102c7948f2510ce254c4348f0d01ba202a786c89b12920b1419b8a031bf20ba2433c36d0c06141479388670ba23c32794c965049a3c1c78d840b12ae141479385d109fa059c43b8909103a03744af8a0307a21d743b186c10e461a3c256818d0b8e0e7c1744f278a0a2882792c3871e4717dc3104f1d8772108278dc50b02f63c8a2bec57d06da3c6c2be8f071e3a0e242058a2110ee255c49089450ba612041b38167122227fc1e2873908c61a3c0398a1510393c761b683610ba6288478dc4471e353c1e1b6857d0a1205fc7834f019e02188278dc2c105413c5e2d8861c9443180c5104dcf8bfa17d42f3487b9cf60ba4162887a9b8b0b042df4d83850a16fa497c75d0e0237922bec57d125e389c1ba85170c06185c2e58d79116b021c45a89569453373c1a8492f9c4e24bc490836d0c0635e42e58d77122524be1b6824d081628a46c18965128a257c40e80dd091224bc5014d8386da180c126840b1af2172c2f685f71aee254c49d894f113612242ac82c511d135e61c48620945321dc434850f1195262e00e8019020d255624f802092a3375c43e494d8e4e1d324a3c1bd065924be514875c922b12842f34911891227fc6e684a89197180c1c48866918f1b0439948b5890227a2433c6210feb172c30b457d8afa05dc28487f490bf27046eb8e6a8feb360c27e457d8a123c6c27e85d10bb23c943fa8509082e1804205857d0c02142420b8617051a3c5c48a457d849a185c310861d051a0de42ce826f002e3c74488885f0afa1d8c36c887d11691fd678d8f250a1213f42e884850216219c3fa88cb118d23a63a1875d0afd232e3008509082e185c1468f17125e252c4a888cb11d2154c6f582c70bde37da463c509082e180446347f59e4a251c2058601082e142427e84850ba2176412686170c42187414683790b3a09bc00b8f1d0afa1d743b187230db221f46e287f4928f180420b850909fa174479288c692570f3c6dc48c78c2e0a3413780171e3a21a2433cf1b1e4a142427e810b10ce142420b860112aa1744793861690cf219c2ec84850a12105c6bc824d0c420de449588c7129a251c16385ef0aa2262a78bc4811e2d219e284841710ce35e66bc8f2784de0a3400b8f1d89023c72792c5091e4713f42e8860114413c8619b8c209e373c6c28484811e3f06d42a64f1b82fe102c78d824d02ce21a44aa894b0aa615fc3b186d91382232a78bcf171e3b0f7c2314f1b837e188478cc5f509bd2a5e0288a969d373a6c2574f17802e09ba77dc0c102113b862d485be9c3f180c70f48c5814223123bcc0bf0ef1235e05088d68def02ac37b4d89879a362256fc05315bd27c615889f0931f0ad44c7428385520a0a76ec0271db93b5e2ca8ed69d6b02dc75a4ea5805e3a926f9c5e91be5080e0148202908b02944224977814a25da3b2c2b10ec911fe057847e8cc304e43304eb788ca3b82539c37314e539d60168eb6959b145c73a4a438a162b3202dc09f00b528c60368071148601bc2cf8a309b6318043018181003a17fc21381bf013134c61678efa9a5f03bc6d84ba99a6234bc1ff8ba89e2b3c3c0464f138086083a788c4230842125c1d984ba9457108c210801f077e28ac1364f0f802e09a2786c35f09f900162b680049e17184c3088f0982f63c1e27e85e51b513c16036806f13813c0e26589de9e03176c1b0427f83fa09fa508ca110ec53bfe16a832a9dfb0de47104efb86d60d822c7c58f0b113be609982369def17941974ef59c06017a31ac2cf06d60d8a002c0050c693bce299810a9de3011c0844eef87a22b2a776c5ef12c53bae48e83d112052ac60128ab09dd305447284ee783ba0ad410a4ee58a0a3b8e24b84fc9dc30ea421584109dbf07ac1344ab1813e2ac402e4edd827a017276dc5930aba10642c34ed98a220dd46724aaf804e2aba76bc26305393b5602280889c5715b47154ed38a2e06ca768c5e909cd3b3e75884e69d9b144c25d4ecb8ba2172c26a4ec987fa2f2a0cac19501153b1e24484a891af00b446b4ec589aa137a761c5450c2d3b06056840e983701ac0388c1a9d7f17642f283329d7b12fc0894eaf89ca14547574ebb8a12)))) (q (q (q (ReplayFast.packedGroup 6 0x390477f417986de006c0bc4f978be61dfe162877e9da7020c7694f958362055c0d74f93879e32327c8c2c50be61d0a7c7c3c50acd3e362a9857a95f3180c57c8e16945705ec51584fe9acf05ec1b78d6714593e2e359874e9f1331346074f8783fa33b27c2c6bf0ce53e0e4ff8f819bf615e27bfc4ad129a37927bec1fd1e1d1f8620683d11d8e244439281670ebe1f846d44f7b93360fea7bcc3d11d8e15a64a685689b830b142448dc09eef0b147bac5ef1ee7121c64640c9819204a27b8c49f1b9d3dbe24f85e69edb102c1e284589ed7059c7ad4f699b9613ba7b3cf5d008a06c248dc0db1235192e0b0864a9ecb0f2c6dc4f398a363ce27b1cb2f09dd3d862ed861e9ebf1674278851b0c393d7604681b09eb712246ba4f598a66290a7abc93b0912244a7aac857067a1f1a7a9cf470f713d467a483609e133c2425d4f4f865217ea7a6cf4906c505e60bc8e169e970dbc0ba8c889e930b6c16e80209e8f0cdc19e87ba9e87109c2304f3b866e226a6ffc0e31bfe073a785c3b30841359e0e38dc29ac3059c2794c8985aa0e1c1b14c87849a0b541c383609197232c643840307fa2e5a643cc89097e33ea465ccf7097e321a43ac3b308490d561aa88cb10ea3c2a5e5cd611ace0ffc5e54f0b9e16254a796c59914413c2e1aa88cb1e1621d643a84229e17232c78584229e5320dc40f88949e4f15644ac4f0b90d20d544ab85970bd2144c5108f25129220e4700889a9e1303c42724e419dbe0d8270bc2691b5121d628985970bd2288443a4d798bc60d8243ac5130b2e1c4c43a4859858a0ce417347638ec61d84347871110b1232e1aa84970a0e05fc27e485980f210dc0c883c501a212ea2bec507092e012c21ec04709750d5621e891f119635e4792843d06aa108c2be88589c0307f4409c813181d35e621e89209ad30b0415248cb887a2182417c1fd167510f61aa88cb0e2610f441785970a1e15f443a4c5d89122572508c48712bb0f3c6f58c5d0e99252e2448917890e249a465c43d09be17d46bc457d8b2e0db42be88ca920f0884125443d887a0d542cb8422887b10f44b248ed81b612aa45ac6031c2d15f628b857c887b10f41aa88b512ae1c4c476850f10eb21d42a648ed92ae109400f80190766083c43b86031212257c421881d06de14441e881fd1512185a45ac43d06aa2514244881d116a2424420895e90eb109c4f4801903a60222437c04b07bd21ae0b3824d1b5121061e887fd90de1c94254443d887a2592389c481084510f6417871310ee0d543fe843d090228444a547fd81ba25144ab895f1086122428781fd0a9a072c3fe84aa905f0d54211471383060d542be842286ab0d542cc8713105e3c94430891d111a20c47848918905f1c4c490481b897e2f9a409cc4d14bd1c4e38983550c2220523f0c24d14051c4e1aa85970b32102c3f087131036165c308887510262574435890690271664420471386aa16642cb87e110ee20bc48b871303fa0f44433881c8e270d542cc85970fc2204c1aa861110ee20bc48b840b00f21c4c1e588ec922f0d542cb890890cf03747948aca905f0d542cc88428fdb158c3f3cf270e991f863088a2b1e151c361e8856286ab1c346b487e70fc23c94433882f0a120d542ce840b0fda20c240ac17f071213f4407c5d90c411fb648c855303fa245a3f3c8610fc31c342848d691c823c944338e011e5a1f9c3f0880f102a3c243f64f2d8a120d542ce8e4108161fa479685530af21d743808f3b0fc53cb672088109c0335a4386886708163cb47008f4312b53d16361874b150d3d0e792850912a6229c41f84810a9a0cdc0fe81cb16753d062a885f11e7f0b143bf8f209c0314241aa859d1e4a380279ec2c50be218c2700c0dd1c02154c2bc875d0d821c0479088231e7707f46074e0192b23c5444f85591c0230821aac6030c4618742ec85cb06aa13f2796c8730a1221a4240854d081621b42a98f310b3a15e43ae87011e593cc60dc86229e5b37ac42b4d699ad22482787c2c505cd35a638685091ad2390440e4e9b9136207c41c4e418c060dbc0bd8f0e9ad3219c38688770a12257c508c0dd14211ff639287290e961a3c3fe8aca967703741778e9b0d8a0f14346846300e6064a508c84303fa255c240854d14220cf40ea87de94230bac479491b9676390248bc5790eba1c042b2488b890215323fec193078a01cc231470d90ce28443868f250ffa35a4417c82f1236222c48b8f0983fa1544777cc5314bd35a67928859923220c40fe88590d86223452fc2c5066e0b9a42cc5530e96159240fc2c5066e07f417347fd90c21c364338a11103e3c9438688591ad21ff43f088150fda203c1e881fd0aa20b1419b8a5f0acd35a62058f25103e35a42a987ff07a221bc3f181fd1dde1d143ac85790b3a18742f685f50fde201416284870e1135a640f881090b31fa440fc50b14563c22386ca1110ce207c42c870c913310dc6b485668e1b102c79280dd12b624141e8883f00f21c4c21b85050e1a22643608f2090d70f4403c871290b3219c508881f01ba21ac42c4e019c021b0a435c86b07a221bc39284ae90df1d2c6f2486b8aa63c94205882d03fa222447f8903058a0cdc2f882e70d861af43af86310af2121c2ce876911f121662058a111e4a219c40f8901107601e406e8f1512b2227c79885590be2) (ReplayFast.packedGroup 6 0x2ac62858ab09c4f16147134ed786da3b5a752c0a31d493a262828fe69cef0dac7ed4e3380a639da717c0511c5d11760538e8888b71174308845a95db0c34773421b8ada2bb4719821a9393100c015805e800704cc37b84011b46195c00780031391404e0368ae8a0233f8c0bc4ffd8a0a3ff2807c0491b6e040a806c1cd0e61402e01d8068a0130dc41048300a00f037473d500586e2185a801c04907b54006298854c9fff37746df8e7a8e63122406c84ab0e6237727fec5290a9924567e389149ff7046c1974ff9844e0cba7fbc5d90bb6033a7fac8ab066e21da5b9c139025a2dca7f9c1bf06513fc626e89569fdf386c31f4fed891212b27f5c049020d127e24f83c29edf17e47b74fe984aa09ea7f3c52702152dd62d8858896cf30b45c38b7516cd38766fc857a8d6b387435a4fe5884602627f1c60306de3d2a7f0c1c706c537b624e8dec9fbf09541a64845806221127edc2cf06053d664938f59126d1b8e0d781b31fb603040df804901321b861d980208b47168c37186e09fbb02d408949ab88da26aa7e8cfd110413f6e00f81bf062f0c5c04c4fd9877e107a0b9c173035a06dc0674fcf9f9e210a69fc4bf15d134f646c837b11552ebe5d78d3d07fe34fa48bcdfb122e24320bbc17709f93f5e013805e9fab0ec47e44fd3838a05927e8c84904aa21ca7e7c96504aa236248ac5f912293f36133858c9f9703a40104fc985a20b4c0104fc785ae3f1a3b9c0450ee53f1e16c80209d2f014c74b4ea19d420cba491c4a91d8e121c4914fc582360ca27e1c0fd06113f062fc84a105b2179a7dfc6170a22255a7dec5f91bbd31660438c589f7703bc1844fb98bca0caa7c7cf8f10ed1f061bd87c0949b049c5264fb3818603142f34fb18b2a17fc30b4fa98a2e26ea7cfc52f024e13527cbc59506ea17fc7a5c5110c2d3a3e251842099473a3c1734c9f99462de42008c9e992b043c64a4f13837a06b2558c17b0a0128ae13c8ab081f703ec0ba836f05aa0e141b147e18842140207dcf9701f605e43f084dd10ee28ac4b28f5319da0b144554a2b83fa210a2d7c83d03fa21c216dc5510efd03ee30181790a221f842f4836f0c2e3e5c26e8f4b068e3e9479485e50bb60b6c51583890c42187c1108a9b0a8616bc21180fb03663944789824a81f7178c2f280fb09720f0c7a44f539e8e3d4a7cdc5530af13d4e7a9833b108d3e5e3f0836f059e03f47cf4f59881a23e274dc1d70a3637526b3c2c51f0d28b670083008fc328b43f04a5f87a23e5a516c5d31f4a0b5416782c30bca359c516892110ee297c4a2884303fa3e641e889089acf05e45158f591f52297c7cd8d6694bf20fc482894114be229a6b3c5531d3612247d88833105a359c4114fb18912154c0fe8f9907a222243bf88f89f53216c439884710ca0f442a98489191a17c44384f5982f221847ac8f9b871225ea74dc927090e3a6a7acc90b1062247c446890d09163d626b3c3d11f5128b62f28d66945714a451647e18fc23ca44b247e19f6228ac7cd817914860dbc79487e09f633ca44904a438a4e290a7cdca2b1e52259479488431e523ecc49085970c0635fc4a2887703fa3e641e788f29f333e647634a2b9e523e6c51547e18fc22512515c36f124228ac4a287e112c928ae1b7817b1b5205e4288852b14553e6e79489650c06210c49c8921090e165c6bf887703fa23cc1e78f9a9f5727a46ce4fa7964e1c927cfc303047e0c1a50ec51b14393e5e1e788dc9eb3154c3bfc5f30efe207a794c1751f4d3a6e44a8f971e5137ee244848b121533ce2888529102905e60bc894895f337ec6ba417982f2254a420cf9f05cd05e657c893b02f20b3c434883903fa210428a82d505b6174c2f28f3b1d363eac3618fa509b21d2c47f8423068e2b2c2068cf3078a10f41074af982f20b3c434883915f22102799c1fd1e662b2a79cc3cd11fd2be60bc85e50a2a0b0c0fe82d506de05ec2808af901e23d1c6764af98a2a12ec0d884451e2105e64a9855310823d640bc85150bd20dbc41c81fd1276255c7d288ff081a3eac24a85f51e962be479d81671e713eae49d8553125a3ec42458faa82f321040bc88689f6f0f5425d4fb58b8e13ba7d9c53514853e3e19e87de9e733e3c399875d1e7213c27c7c7010d820bbc17380d10b8a3e3c25d4fb19e96255a7d6c3870bee39027c1c33711293d6624b8d6682f30dbc07e8307060614540bc860312ae0d1410682070bd638046b984bb076a17d42724e01840e083401048419082255a3f0c7e11211321e2cb8462908325247d68f590bea244c49d8f571082254c2a9836f1c0221a430f86210b3a146c6e1816709de1ccc39a86c10ebe3a6c643857a9c0317ac31a81670c3e3e942ce8f8311fd21064a98839070e226c4208e0110d13ebe3748648925f24bc7c64fad9082254c48988690aa63d2c49684871f57226c7cb8e9a9f5317cc6464fa786de0e241b1484186de17ac167884112a63e9447f89130fc224ea539c34514e53e962cb88b490830dbc2f586030a163e9424289530c2e165c47f884112253e960bd8635059e17ac1b78af90c3628b259bcb3709593e8e7b486bc9f4317cc162873a9f3b3e743a64f9f989a2b2a52fc3d103fa297c3628f9d8e4e3b1a7cdc4a91f332534565463b8c761d1262dcc5b09593e0e2068f829dff036c1754e4185aa)) (q (ReplayFast.packedGroup 6 0x30246548189188918163028fe8974706246054b9382c601a25a9cc0518752d465a98b9316a209cc5aa4b9384ea09dc5c94b91830e073a5a9cb53172209e45d14ddf893a140a6c1c6130b4e360c81242df803e007416f4a8b84123eea542c4a320e627da532c36d050e296e0df8da8941f17f430b455784c60db41f0c08b05450b961b8820905390456299877a8103045406883350102283c52d83e10aae417c53282e514960e440df8a8494cb08ec1f0455781a2155c84343e194b6283c1728081022a0f84532833501a2183430785e91516242c498908711c206cc1e780431bbe41e42008e93073629743b88a609d2717a456d877115b9377e2e585d302a23fe2545c5cb0ba6377c090822702c9299653e839b1495296e50783370102224426d889a941f02042f5886309b621a22abc5cb0ba6377c090822d02c90f86534839b15c9037e1438e4681030454068860d0c1e17ac52d87b905ca283c0d98a651ca2037c040823b1525037e11d89788103045452d85eb0f720b945328e93015e020406ac4030f8d02062f587b90bd21f3c06f805d0c7a0aec30780d10c1a283c0d9807301aa1e143c387d9010218942ab8f8b0f6a2a2c14883d91511020615d860f0c1a06cc03987d90bd20e942aa8f8b0f6a2a2c148808107c22a227c5c2811f16159a749c23b14952996307811501a218342f58a5b0f72283c0d985e90f9e037c3e88f5306163a4c83c909f00ba18f47088a83213a41fc53489f909a22984233840107da29941d38a5ca0ff18341cd8a07099a15343ea507992ea3b761cd89849d27183c068860d141e39440d94a5b822a04c409d89f9067a18342f485eb10c613342a684e6941f41fc06d80dd0f6515c6749805a822b04542f58857141e3b7408a85eb20f217a4430886d0c1616fc1e781b9029e17ac43688710aa217a4430859d066a174c51d88470be22804108857114b61d4a83cc5eb0f7204f47a981b9066a172c2e9832b046a26141c7898c822b17a483c8115067a1f3a08ad07902560b9476e8a0f066a172c2e985e90bd6423419b8114a0f33b7406d80dd20f21ecc0e987d4a0f3136c0e8880a822b377c0908229046a045276ec5e90bd6242c83c8862822b25e484f897913fa3b7405a8e03022941e684380db0fa2075c4964a0f941e41e485182e5066a172c2e9823b045e27f41978a7506222242851c5eb10c541e6507814f0bd608ec3e8813d21420b944314a0fa0f217ac11785cb0ba60cd40dc832b1ea528065008aa50622283a83cc4db0b9606e42d99078a143091c4bc4a01861e0c34500509f815602a4572509d816a045284dc1dd043117162e282e68d371a6c81750999bee158a575c2b705522baa10bc2a9042d00460088216a11f113c1ec4a65808a17a45308975004e018c31e8e11205e423c532844507c1425e22789f4a12b154479e50939cb601f2848c5eb10da0374408508fa05e0e941d983ed08ce2cd24e4c0ab1391421e2f59086a11b218419b888ca11703743fd508986aa13ea843c8630bd2242c842c0dd1009420e2f48770a1031ee40fe87d8a0ff17a42f588610f9e035c401507d9006036c3f4507b8bd61f6c06d8870a0f3187c4ab507787ea13521a8c2c704aa0d424d1c5e906ea268a83ac4cb0de10efe1df84f7084d41ce0e084fa993b167464e47a1802e1e82838c0410121245648a8020a0df17d429c86209fc307047f0506d809e014402a8b7aa0d7013c05482a7013941a62f486010a0e185a6ffc0b51bfd419e01c808ca0bb010c046463b8912154c1e88563081a18ea6e3cdb9090e371a5a4c48b16912ffe82e8bff031232b2832c279014636aa831c0c1018a13f2830c515097525fe19f897e932712044c9505f8c1e18340d6505d83162ffa5fec18b030a2ff282dc5eb060618242f34fb98bb23ee2658c58504d100162398004988f027c0304c03980606240c28c109807300c0c58cb0987730ec5f04c0d981a2f52621cc41030e313a61dcc51030e310a606cc3b030e311a5ffcc0d030a2ffa82cc02900bd0f9e02a83e70c65415e05c8112a0ab3ecc080505395fe099a828c02500bd30d62cc8597105601e446e4c2f880230d25b9c01520a10d3e165834e96bf04ec5af4b65985e2dcc5b24b5f839630b45af8b66a0a300741ee504f825a04d45ed4c7d99060c3463e4d139a26341c18a8d429a270c441878d128ddf1bbc329480d8252005403447d7901a07343eb45a588ea1692826ce510495412e20d89f6a093141429484fc82930524823c0bf0251411606e8c20a087141c779476b81521dac030504188ca11ea81fc04b041d40f67e4802101ca0c0a81dc36b060d381e2f08e070a0140e6126887ca06f107427d50358c2a1532819c8a3066e21c2333c04f0ccd40c601380b7030a029c0b68fef00bd40be23583ab07d940b605b816ca05709ac13381f30b0d40a62a08482a04f11040458019083d30be09c8133185d40962d385889dc7141c77150238e421bf2597c379165d36fe6df818ca0430dbc1b1501f9e5a05e280ec4bf1a19406e1638630a0332e6c2b68bb4954f2a9c03050178e8e1d6c5438f8d03ee093414e50158bd2179c2598306940b0db45024fe79412098c6bc4a098b2a2822389c4230b2e1c4c4f446f788ce1bda141c31105053f6e0968fdc9357146c4d54fa9810e3ea27ddc3731f75) (ReplayFast.packedGroup 6 0x8661fe8924839300445f28467044a2f5402981c917a202bc10c84bf17ce071c0e08bdd179e2aac15a831500da390c717899f025604cc5a5822d844a2f545678834843300445f281c917a202bc2338003169608b45ee81bf179e08641869012843308945ea82a917b208b45ee801117ca07245e88467015e000c5a5822517aa08e41218bd317b60c4410c430d8492413a116c01117ca07245e88467015e000c5a5824117a6263c11641c980222f94233822517aa08740da81bb03722d2c5e78be717ba02ac25f81c8842b090c5ed401180222d2c10e8bd1044a2f541238bd9055202b40088b4b04822f4c10e8bd1044a2f5410a8249209e2f340e181bd038a0c345ee8bcf17ce267c036873f15bd08561128bd5075a2f9c39f821500da00245e781bd037e2f345ee8651062a22e21d6c3ad038a2f321d6c1c1179e071c5ee822517aa0c541d688b99c1222e239fc4710e7e2f8245ccbdd044a2f540088b4b048220d67738bd2842b00445a5824117a608945ea8053013a39fc6d18def061a08545e6430d844a2f540e18bdd04922f6c1868ea2842b00445a5824117a608945ea80530ca22aac0df8bdd042a08b2328c011169608945ea8111062208b61248bda802308945ea805300222f740dc81c3037e071c3818bd1179a2f3c5558be7014e01b41168be10e7e19446d188a90cae2f6c25e824513be2f645ef82a9005620d2328c01117ba071c5f38703037e06e45e880a7045a2f8439f8bcf00da08945ea80530c860df45e9865101391cfe2368a6b17c519461128bd505521cfa116c01117ba06fc5e7806d03722f4405381c717ce070c5e68aab0e0608945ea8471097e3af474b8da317b2190c1be8ae8802300442de8bd8802300445e681b7072a2f42008c22d002216c45f4422d844a2f5418a82b5136608b45e880a70ca2260c45c4ae984762f4a4d9c66f1bde08945ea8315046e3b9c05488b997a61cfe11d8bd88e7b380c41247038372070c5e8813317991a8657f826e8b4b08945ea81c5038e06ec5e68bdd1df22f42112c225214914865e8821d16950896112839b071e2f440dc8bdc8567088400f83f4846302a41be422d836e06d45e68703179d07ae0dc81c3037e2f445748bcc81270704310401183d600445e881b7036a06ec0dc8bcd179e2f9c5ee813701262f6c5ea8245056608b2008c13f17b600441198bd4802304ac0f58133179a1a845f080a7009e070c5ee82b9037a2f3c036809d0e7a39fc39f8e43133e38d40e28be7046216942ba8011097a1482008c01107e114865f38bcf09ca138c772852109d62f8c21384230766126476646a189a2277c1fd84e509c60eec187c50d097508c62b6876717c108b60e484bd097e0fe45f041eb88e611d42378be117ce41d45f14093812606e45e886a1026608c45a5409397ba024c10e822d1a7e2f42049cbdd169607ac03680010012024c5e781b517a204cc02e863d04662a0c4d98bda83d72d2c0f58137044b08cc5ed41eb96962f7415c8e6117a206d40dd8bcf17ce11d40f5802917a6088c11282b381522f620f5c1bb17ce11d40da8aab179e0ae4028883501522f641158bdb061e26cc33782b313e20e0c5eb834903d622e2730cbdd045e34fe1ca8bd88d431a84118c22d04622f641cd8bda8d43071c5f38475037e2f3c0368b4b014e1a8415690a495d30cc45e74225817201b471786a7061e00a411246a19a7e2f8403690130d4e12f401589df17bd086610e8bd1015e04d410c856d17d2071c5f381bf097e2f3c0368ae9055216cc5ec421983ba08745e8813504321a846d18117097e071c5f34215861e077415a82150d42267c6d18e43001204424c7c30f043a2f4409a823517aa077415a8215131e1a845e78da3022e12fc0e08be6843b39845f081b917ba08d410e8bd4a14f266c1fa50a5845e2f62730c15f103701a4192c01907e908761208bd304922f6c57686a11b460c340da81b7103642945e7400b80a20c540058e43064a267c006821c801700240058e60a0bf0a9c82f50a59c2a2f326c6c4691b1908965ed822517a5428e1558632a13b01bc1588e42953f0ed454f5087848e2f6240dc1b7179a06ec40d50838156018282fc273057d3c2e0a885dc9c830474196400581620adc2008004990310ec7854a3f947e39e2148c2910ee530f62a184d497ff17dc1c3836b0c3e169c7204bef97de29ac1fa801f077a088444b838b0b51234e1808dd9008e040a467c49520ed0b962cc82c105c922965ff8c3c9143234c1bd88a48f8322841bd88ce898f133c26385e68f7b1f043de4bef94d6417a1b3c36d06cd2fae5f5827704e62fba5f5cbeb04ea32020bbc50b02ed417e82f83f8a0ff145c22c505fa0be164483785a8a0bf41bc2d48abd0b19410605a8e2e9ff306747c5c0410211298e02285e914c53e0602481089d0f10ac820447b9d0e11ea6e8c54b09cd30b6022908296e30ecc1ef4b67801e0fb21b3c367037e0d822a4c549090522fe228848291730b0413342f38bc60bd417982d105a60f0c0268020911f223c1bd88b8912722fc1bd88928983122c2604b6382d237425afcc2d16ce2d7c5b1813116e13a4e00f83de9b0301e406e819299a7122406c84aa995314445074c45881a3e042764c3b8b36360261cc2550c4e35c260accd30266324a605c48b1e79302660a8c38980b))) (q (q (ReplayFast.packedGroup 6 0x7346df506ba0d641f406c80d710c141ae3e787b301ba1ee2828d02512ad413e1bd834e8fe30dec3f8503b858e33b2818c7e9067a1eca816c3cf0ccd409630a8fa6a03f08bc712829aa00b2dcc7844fb790b60cdc44442b1856a0ac467e4fa78a663e7e77985f51f0b06fc3104f1f9d12149c78f410b899a06f40854f838b4e0452789c5db0ba6177c2f286a09e132f0c28040cb8196060277cc5f31155039e07380f500412a1620b8a8496c301bc83548bf88d62d8210cc467043119462cd86508a7f14fc45f4ef78a263eda545c3451515264e2cb89929deb027c8284c47804a311a773c18520593b962c89024944b141c5124ecd833a2d2a749c5911f990ade2cc8e8a84370adc10d46e38c121b8a3bcc0150ef137b63008dec9d0717e47cf48158a6e2052740c3b1077612ea73ecf8310c92e460508b909ce3394426c8a669cc31bec323805c888b01141d9844507b938e62c28db29c67176477b4e2f9ce2353a6c6c5511b19389e1d883dc9c13142c80f4e038b32268a6f7c33b1b6f0dec6bb4d8d9f4e36e26bbc2cb063134fe7d3892a86570b541c3832b065a06f40054cf18a1e283a4a3c5f719120b541c3894699471bc428e4ca183ae375264bc59b1441323e0ea888a94df17a4537488b8a1e222a641c5510add12be06e84ae98ff012c749820e98cb03740c64c5987b20f7c0228d9c982b30545d84c3780d6013c04f8e80984314d40bb4bed8bee0e2c1954beb833e07624c5c4b913152fa62a5848297cf01247414bcd979a2fac5f64ae9821e2ba25f2c26503e92f8e02484b91b6e041a5f0c36f02f6385a5efccc7191604cc5cd4a0d82d207341bd8ddd141a0d3a5eec40d15f215e25edc5510e1922d62c988b497b30b2c3b746ef80620f4c377807c8b8b07f43a386bf0b8a1592186c30d0bc2412a44bc62f112d0c566758cf1062a320a5ebca331cf1000e233800297ab04e481847f39cd60bbc06b80db0fe52f4e39e85611b76005c08045c98aa217bc2e44bd1858e328a5e1d07303012f065e1842d17812f3e5f98ca0931701244c583de979b01cc5f58c7f04f2323a5c9c0170036040a425c85310960f444264b7d809223020a4c14916df070c8374ab788da2ada4aac047008606c2062c0c512a92cae2bd8b2b06992c7e8398b1e969701040454ae981ae0ce40a08f8518412b7e79d8868958f14ac0bb4aab8b2639f254bc01f04cd28ee20d89329433056480549b3868a3eea151c59504c60db415149b18b2e35da4c7c599041635a24c1c0f9042925a62d3861e91b717fc4b448b987ae3b321a0c2cd068203cc18248a9859a0d0451d485d86ea06b241ac2cd06823ef2412c371041225fa406c59b05360a9430a836d1c4e117a400c46308be1f961d984268e7f14e4526473d803a006408047038e06200406b885c8e07036406d87e486a30d4461b8c97027a2df21a8c35116de04dc6324351826204bc5db42ed858e07f41a8825504fe0624176466781ba393c25746518c021424320c5eb200916961b98a188afb198c07145218a2a3c2228fc1671381140e7898164875f1654131858c875b03fc2be8214861b106c4b742438b3631620e4c0ad039108962e98616843b11145854215859e40ea109c02b0806420a0f5c401210507261568e428137165415240538b0a09ba008c26f1c7209a2005ce391dbe0da2004c61d0bae161a000c001169608745e8800917ce071c005400980022d2c0298be1001204ac40d400980022d2c10e8bd100122f340e1800b80162f72004c01117ca11a40f5805317c208945ea8009037e2f7415a831507f229ac25e8be300e22a5a004c001169608945ea800905522f6410a822517aa2f3c0088be508d2014c5f088a90ce21d041fc8a6b097a2f8c275851e80132f3c0368aab00222f942348001169607ac0298be1044a2f548098e2f097a0c441fd8bdb00322e4a000c00100222f940298be10806361c5ef400180222f94000846517c611a45f3805320ea2f82000c01117ca07ac0e4821317a200045a5809b17ba070c5e68243037e2f3c1128bd50012058c5ed8311115219bc1cd8def17b208e484d8bd2801300045a5801117ca07ac0e48009044a2f545678bd3075e421a121c00900222f940f5822517aa04ac8278acf04862f4c1d78bd8813700045a5821317a2002e1ca8391042a2f62004c01117ca07ac0298be1044a2f54038806d01362f8c5e783b9037a06fc5e68bdd001612f41fd400184262f440088be503d608945ea830d00da00040048bcf037a06fc5e68bdd02663bd44d8430d84262f440088be503d607241128bd50b4a19045f382b517ba1c0c41286470e3a11fa116c71d08f1084e0088be503d607241128bd5043a06d40dc8b4b179e2f7403682b50c8107ae05580af0a4107260e48b4b00a62f840088be5044a2f541fa83f914d600641d883bb097a2f8c22d806900e22b1c095811f179a38cc5ee81bf038e2f3c2818be709d6236a0e4c05317c207ac1fa8a6b07622f8c5ef8071039107ae1128bd5056a084c5ee87030e7a07aa0e4c02b0ccd014e0088be503922f340db8bd1015e06f45e7806d044a2f5402981c317ba0ad40e28be7045a2d2c2008d8c845b08945ea805300222f940e48bcd036e2f440578467037a2f3c03681c317ba0ad4721899f1c6a05441168069061600fc4068bdf097a) (ReplayFast.packedGroup 6 0x1d0c3b48d34834701140d14fcb8bfa40ac7ec90529b1b24cc7e58ee4909f237442788e290ab1034385484f91be23ac1e8884f11dd214e7ec85e6909f3e74733484d8bde15443c9484b909a215442588531b1a213a112c36d044942ce0e38a2e9af3098c6bc83aea1630d1437a50af86de395a856c8df14be23aa81bc2af206e0082742c5050a523a12527c36f149d42ae31785e6a117422c46f50a981ca28b2852c5290c39426e1038e010aba12927e5c55d083d3a167cf84e29a3306d40d94c858b2e3642017c02f04ee077c03d8e850ec931f607c8fca97831f1c19d888296b32f045ac4c5b87fe346218ac31518b631f46425087874e0f4a325c1670c95420e2cb8782a0fb236c0bc50778bd241ce2868a0e99cf0ffc6734d3f879e154469f505180f20a02818c9931116102c28d8d6ca04703f48304a558a0e29527f7c46707d93ed6274841e9ee7179425d4f6f835a2bc40d44f6986ea0a727b1c375010e3d5e2cd82a49e771c94593c551164d3cd607e837320c238f62f283029a2716cc1254c9b9a26326a6fbc1351715378e2cc86408f6f15443db4d6b879e3dca51ac36b136108963018595044a28d2176c7450e9e189c35986c705d92d8e2458b629a6b17cc4704ca7a0a6163260fc5f7183d317e1c5906e983f05e4604c38712d12fee5fd8c08980b2714723850f0a392fee602818b030a2fea32dc0b10cb5301e6038c290162307a603c0a3014a34d25f9c06b00e2301a27bc4f71fb127c61b68360922b35cc25d46db9ede24520b7c9f106961b6c70d816e894b18042f382af894a0aba5e7c1d70a222172157c4a300410386051802d01c109765f98bcf17ee10c465341e183c20abc12e4c339dce3fbc5ee4b6998662ec40988b68986704bc09b8c5e8ff330cc649813d16ed1fc63f887f88f0717a43c14caf86aa289262dc311195d038605b818901c12a160658509150a3f225eec027014e04e402e4a9186e2082418447f3867e2a423f4c5e50932126c70085a48f6f0f443f3870c8ea3117c76a84588cf3037424383d118b51016245816917b90c661ba881706ea204402d88050632200c24383710fd20db43fb82c70bde1544318871f12561fea19ecdb92046101218cc37106ea1fa41b687f7058e016c40286150ea21ffc18c87fb067a12ec24288170bde1e24408433d86ea1d443ff83710fd20db43fb80d1067a13748188e7b0d861d2c33c4789937615446fb431986ea1d443ff83191ad519e640b8de30ff50c661ba805b100a19e424583710fd20db43fb82c70632153c3f9863086330dd433c84e906321edc40e4679867a0db41ba87f7100e19e41bd87890fdd19e61b88375067a201c3f4836d0fee19e41ba87510ffe35ae3fd87451ad5378e4dd88109ad7204440b89bb8aa236823c4c379103a17dc29486208cf3189c24b8e7902ce412440e431986ea1d4419e83710fd20db43fb82c700b6201430a88190f1219e43f7833706f626ec4038497058e137425c87b306321b2c3688e7902ce3c4428049bb8be6122c5ec86cb09ba0c643d9467986ea20641b686150cf2007424c83b31e1226ea33cc375103219e44ddc807103a0dd43a887ff0f12103402d8805091626ec2bc859d18cb0e2c71049bb86e20dd43f4836d0fee0b1c02d88050eba1d0c3f9c5ef102d19e62588751067a185433c8529084213ea3c4c55310211d461ba833d06e21fcc1ba8811067a0dc43f4836d0fee0b1c3c4878b00b6201430982c1090216fc3fd859d102e17bc2a883e919061d4c35f86d10ede0b9c245848d091e07ec10088070c5a1d4433f816d1cf11fce26e90308f9b1bfc6f247518fee0de41bd87ef103a1c8e2fb85370c411bfe1f485ef0c261d143a687510dfe320c79a8d6a867b0dd4405405b86ea016c405805b1bc61fcc1b68615119224ec0b487cd067a3cec3ea85f909b2244c7ab80dd18ca1b4c36b87230d1a1cdc2568a1513fe0f142178073081626ec47f4c6582d239e41bc839112ae18846ee851b1ed21a1a3e6c7cd1c7a035c6324e3d927635ee0b48e7b0d7a1b14313868d1cf20e646ee47cd927605a425380dd200e38f435e889b1b96189c2fc8d7a8e071f343814dbf9b7e39ea3f6c3cf0fd9393e0b4904e819b06040de80cd003a41da400c6150c26200271ecf211bae413a6bdce7906f2255c49d8f571ec5319648984d90fa92f5e7528e3d1c91203640685be8fe7016c1b888688f9b0604066801d03820fd452647b78c26169c6c18d850b0d042600e801902111c0e2f185e10d830494067467986ea207202dc4db00b50816102820b00410aee38187cd01ba1eda0a2c18d0d121a1c3608dcb1f6a0ba202dc4d71bc60dc41b6905120e641f406e90830bea14b430e862106f2016c3e987bf1ba605a45eb405b9bc612f41b6833d00b6238c4618667079e24f202dc1cd067a167406e837506da09c47278dd30e4a1ca43af86e70cf21a3c36383a3028a050463281930fe63c8415d8e1500e607dc334829b0b4e396c12688d51af6016a841c7df11b240344a2507d8f9e0cf40e680d7116e3ffc486507390c22124432900d0f7141461ba83710fd20dc41ba903109ae378c1b68803100e1fdc8358e4f9c9e374a6f1d0511d1206f429383710c2a136c8398de31ea541ce82884db06da135c744816706ea40941b8906b10ee207446c87df1cf6)) (q (ReplayFast.packedGroup 6 0x35362f48601092e179a69ac3c51b710986130829c991301041524bf581fe2fd261ac14f0a99309e060818097ef354473d4bf581d600825e0c2d91ff52be62898458954f08341a04a2986da3f9a457c4811ec6090c566804b16e122160608102909f04b46ff482b81a623ca3e1c1d713a23b644d8905c8f273f4c2a647638b320dd479546c986ea021c28b81ae8d17165c6bf46898a1e34d233bc517109d19d6457837b110905161658255028918d62d3826e886b2bfc13643eb85aa07140e0800b06650eb65b989148677169c2c88fca84a725a418985db03820d8a0c9c16909162be20a2c40d091605a451484f281a7239c0a280d309ba1f1a0a1ce030bd2145436440d391ce051426b850d067604ac2f488eb01a63d540a18f2d10563dc442b88e1039a035c17786bd0d8a372c346819300f223743e183c51d21050e09580d31eaa0cec0a28857115a073406b8c271b7d034e475814509ae143419d8183025617a42fe8de30f260dac13e8a6f11b61e643cb882b11c2237461a88f1039a35342a98635092e412429483ad02ce06f47928a250122063c477888308161bc4344868b021e1d8c33a870f17ea15fc0a18141086a0fac12980270156034c553463591e22374470836b0306238c245840d0cee059c6448635021e220a33bc67709e518d6167836b0c6a385c0e1801f084a023c5fb4793867623ac0a284d7025617a441588ad11c207346138793178217dc8568df5092e3e1682485291f0937d647885fd11c6122c57c8df48f27051419d88ad184e135c4708793092e41242949031110617dc7c24793828a0cec4568c27039a135c470882b0bd217f4471848b0f2623c48188af9110637d646e84811362200403990c50a3637d23c9c14509ae2384471848b115a17a485685f711de1e4c4414af995f22d026dbc5f50a661882364c36f20f90cee473908b21621fec0a284d70bd223ac2fe8ed9067620bc45688e110ae20ac7be86bd0d9236da858d08b0ff6051428685fd1bc60cec2f480fd06e61fa447589b120c23d9c0b3882f028a135c4709031115942b62d38591217a3f647e5cfcb1b19422e4418fa38a6243126a8c1691f45309e0b38169184e238a6a6c3351eaa2f041b58946984f125c8244c23819e22e40104bc99e223c225acc25d16b204dc5adcd4d16b610b42158c2296b7352c2188c2696b32d645e4842b08622d6a6a6cc291aa210bc6a64d19837e14c431041b19a3206c2844c1bf20dd1fce07e87f2a09f03f473b503186f6413c5918d769ee33dc442b4fab83861352281c2410a053dc60fe882a9e831b9472889d099e72e4c1834ae9839a2ba20a2c14511bd28d61a98d8c828b05144734a2f84c636323e1c481190a01cc0c981cb039a3ff481887c2887314c4792427d8bd628d20a2c27d11d60514517843910ae422c26d88e1090e14c479288ef1e82220a21cca2f028a23ac13e85fd0bd60dac26d89b10ff642b44708487087212b406883451ced10e62fe836b0bd626c446e87250e1e33cc308850511c6375c4158079087210dc23b840d11e20d142d386f51d0b08ec2df4cf38e960dac2f588db11e22b2c0fb90b0945f23ac13e85fd1ee220be288836f1db2236c07d414591d609f47428f5519e604143e387fb10ae41ac0e68fab0b2e1204287814506da20bc41541458a1e215c7aa85fd136205142e888e3145e14a48444fab9eaa09f41ec90ad18c2138c1a38f9f870e25ea0a2c5fd1362278c1a38f251912146c0b3814499e73a14475827d19e63e7c3e3885711de238c85680db0aa21224256871f1e7a220c1c38faa9f3f0dbc2fe89b11ee3174c7944e8591d609f42fe85eb06d626c47b887c711ba42b43fd80d909c61da42ce85a71d0a23c4471840d09123e6c561cac309593dc62f585fd0a223b6485f80fa9d1f15747b8485390a616326ebc2cf068a402269ac59b0c8128be2948a2e916b325c45a80fa89ff14a48248e8f09fd19e66eb881e84fb09f433c88e70a1214a44458f9f158f07542714a3b8b2e169c20d902b147519e646f867911cd212e2d383130c3a17640df84fc8cf322b413e85fd0a5214147cf86791bc634d4475467984fa2b1c29485051f3e22b4475884b058e237447088ef0ff617bc2a886789a6b14a485e8d34958f239c86088ad04fa17f429488eb158e3b648618d359a6a43162fb838b0c412b1e2e88ac69a6b20ac470888311e2121c1bd8d34a187127456350c184fa42f447350bf8bd60dcc46d50bd8b4e14a48528313217717640df9048a173154c12a8b2a9a6b154c12a8d348f27154416585f10f26413a2e4c6c70b9142de2f182d120ff099c7724fab92f6138a13ec8df04fa239a6b0cc3b19a7172c522c5a7143b25a40e3861c909f0dd40438fa90362102c6b0427d915a213c6698fd904fa23ac50e8a4511c52876287848114392916240859710ae20ac47881fd04aa3e641e28d9120fe01cc205827f148a280a13ecfd911c617f42cb8d7f0ff605a424484810b2e403441588f10f8e0954647851b1f5613bc03987351bea06ac1d0827ca16b07542a64fd98a1e377624085310a9a06e41894cd3909e143c24088ad0bfa378c6698a1d91c6122442b87fb02d203746e9871f0e52372c34784ef143a3772669c4810b2e021c12182c1162a27a2519c16919a628cc1a74d3585960d3459586d30b3a) (q (ReplayFast.packedGroup 6 0x6d412e84e31d1238a42a3854b071a17ac41587bd0c5634f486f845b88b636b45de47bd92ae10fc0da825d09c63a242f585470a9638a40db81cb07b2236c21187310fbd10fe60b830305a60c24103820d0042178c2ef85e504ba255c2f584e310561ef421f89b107b11ef618185db0bbe1794184838d0bd62d7c3de8c73019626c47868b110f6531ce29389ad0772135221fc1bd09a23a241e180891a261514761843f11b6108a315c5ff0c5522c63008df4910f15442b189bb079e22c41bd8886982f097486f882b04ba0e3463c84e3071a255c2f58d9309a2177c69e8ea71779097612e8a0f12ad2dde5ac8137826e1ffa12ec9570a1a0e342f584d704ba0c241818e2f040e08342f282d31f921b8485183b11a4e20ac09489b3178631cc2a588db1a7a064c5b483511926305c5bb4c73871a2d7c3de8b11103909764ab84d70a1a0e3425984b9208e43a42a581b50a8638a427e90eb04d634f44158bbd0de231cc22d819304ba38f2875c5eb11b543a64ab84d7071a411c63ccd3d026a1f7a638c3f918e130561ff8cd697132b0447941379166222450688fa8217042c2688c70826b305409b813f026a2dda09bcc79026e2e22807c2091f952e765ce8b869fcb1b847494f79803a141c793c41d1e11356e0de81c306c5344e1c68bab0fe22ef22c7c2670b1e32961108d1298ef12dc46d41938fba1ecc3e887d30f7e1f643e581930f6931c621183c2946725144558a3312411cc65ac88b30ffe23dc39888fa84bb09745ac810f11f128ce40e8a3311b131be7cd8f270af1315e4a2890912be3de44904419883225ba5b6cacf00d200ec184490f9a5e139a47ec90f079623f247ac3cd079e23d2560cbb7194a31da002cac118da2db462b8c6f000a31c26a9c14b09a933ee1ff8cfa98a312e48074c418c023f925decc41177a0ffc2018d5a9883355c5dd84011aa52eae5a98b4d07fe300c0008c51030e31025aacbab08622d5269dc403080234ea628cc4f07fe3142870c01d07bd3b2613581f49d53145428b83d8993f043c5e64bbf8bca12645fa8306977b2ef41fe8bbe98e7116c4448b590f752f1e5e38b9a84bb09743ff88b3105a23ec12a816918e530be1888b7b993e30bc5bd4e3d8fba2d644824c77971e31dc09a8b7b9d522dea717ce3d097537de28984609ac7106481e4bc79a0e10046854bc5978a3b245e34d1b8c5e162266dc0491f65316e30c85fa974301241ef4b9da1c2336a5cccc5b17392e5e00e801902052e565cb8b9907fa2e525cecb9d17412e7e6b18c0e973b2e741fe8b9e98b7316c20184011a2d316e62d8d1a9967009c0128000975b2eac1fe8bac994b04dc6178c9e98ef37dc64f4c2f88060ffc6524c17827a04dc6174c13982e10046094bb79c5e31dc6598bb6a14712e41ea90a2842f07748328216a1cf071431050e5879e1f9c6f550e384aa20c27c9c5531f2531de63b83fd176543862018cd49b270c0418180471b2515a61e785691255437e0248be7003a040a86ec4b30bcd0cf61e5833ca1b714b48624f6d884e264a3f0c48120011d6e3a3875b1bca3db47cd4501892e1f841d98500a1b3022c15b50d7871e3fa286ac4db12ad434e168826e9caf180472b50c3868a430c2ef9008a1a30c4426150c38bd60dc42cc8a9104120b044d880f301160a92647c531191d42be2a9909884c3007c16082050b320db413050a3a1460c0a3f0c4970fc142a602d8616a06b18042828de29e4b3c940814e058ed214b47aa85ad8b5a3812345c5fd0d15408e2fe8de29f970b042cc8fca9eab17ac7aa40c78252071482380c7036e40d418147e98fd2408a826c5fd1c053f2e14e82a51ade41320b9c129018e05ca507c59906e217a42868f2d141e0e347e550a38bca430a1f5c2cf21510e161c283ea9f0b180c85748b58a2e22d2001c0a7000530fe2ed8f8486730ce461f4c8589023212527c50b149d35e61b68d788dc7181c3714bf380da2fca1aec35d1e253bde24c8ef6a0cb0aa483242f38bca0bca58fc49d163d155e05690a28aab16542ab43c9879215542b150cf80823d0a866c59914dd432e3788458a03f010401d901f049543263788098884310846bf4f858bca3e1224dc5e509361264700830491630f3c1e688b08107020c0264fc386e63f0a863c5e51dee430e1688bf511723f22860c1b90c4140f61a28fc9207a006c51650a9868a0dac8548e76a16314a451241438c06050a3b5c2a90ed53d3676c8956995717842f185d7019e30ce0e281c30c411dee29c877a981b13ac6194bfd82fe14020bec36d003a00540be8f4c974730345fe8ba3195542b61c4906ea11714c4311507da1160834103907ca1170dcc4cb830901f23f2283ec37318fa3f241815031859e3fee1b586f51ff606fc6da4ffb859e0dac37a8db306c133ce1688cf29e573cac14e4fe78b361e0a7e5cde305ca167c04c4a7382b612ea4d9c5051e110d9e1b685990c060d9c14e82a10ba63b6478047c38bd629cc1b980ef1366177c3e14e41871639027d9cfb30205369e29985071b4d3dc60ab854c9ec7376430a89148667175c1994f5586e63d2a08ec11d06513cae78082a0988b15646224f259b763eca71fc603105d09f6301827c9c2f38fc48a48d3859a234c6ffcdbb1f8137d62828616984312746104dbf952e107a6bfc4970a0e354678480c10a01) (ReplayFast.packedGroup 6 0xdac06380e112ae07a4415838d07b210fc0ac8d41185633d46888d3718d2077415482791be21adc72441ef818e255c29785fb02160dac07081e910560e3430981ef09020974770810b01c2031c4ab852f0bf60dac1c6882b0c2a07a40f7888f04060f14240825d04760c142f289210f2606d40dd84fd1296257c3fe896484bb0dc41b586090c2617ac0988bbd040604d410682f704b9080e30485eb05f22df20f7c10b06d60dcc1b880c701c2255c0f4882b02560e3417083d9011e07bc21f8d4118562eec494863f0d320e7411d822f04d633d46888a7b040507be085837306d60e341b88615018e03844ab81e90c2620ac1ec808f02622ef42a585410b6216f40f782ff02ca06f45d5881c83df092c6b785890b16178c2ae81ef060a107c07280f3206d14be86a80c683d320ac26d8892826b17ac18285e50bb6178c16882d30c56329c010841b00ce163a098ca6b07ea007c2a440e19fe2031e063813101c2042c1b883730c26255c24081351c8e00fc09ecb711b3904d609a813112ae1204085836b06e2031c07086150c2604f40d18d9d07660f7c00b820d036a0c142f285e312de412c2c7413d911614bc27140c781c204d409883d71dee042c1b5838d0c2a182430985eb1056255c26b848113be17ec063849b1f92179c18281e90ac23a142c081e308be090414b8d3d16be1eec3ed87d107d2326a098c0e1026a042c1b5838d06e20dcc30a86090c261e845b983d91a7a126c4ab84d70bf604ec2ee8130827717ac54f83048263135c09487f91a4e17ac2f181310a8606d477181931c46329a098c5e30ff21ecc58881c117861534640826716e90386085836b06e21f0469e8373026a255c1c682e1027a391c1208247190a1fb4634813b185633d469b81b5036e09e465f813101c104f64158d3d071a04f4447c481132629ac5de413d9a7a0e343f68d4118d22eec047813d027630ac3d98189036a32fa3f6c43f105504ee6158d4118d2337409d8ae28f8304d408586150fcd04d609a810b06e610d625c90de826b402c085836b10560dcc09a8b93172e03441c6843505fe20ac1fa8bbd0b7a241a21ac8a1111e1f042a887ec826b03ac4ab84d70252042c2fd836b06e60bfc41580ff071a0dc430485eb16d234f403484d707f212cc5de84350902022409a8b5896d3255c26b810b0bf603fc07582f90c1217ac31790dc898f16c45de84c707f12d663da87d90f960f3453d4b079086259446c8e9f11552b8e0c587b284bb230412e83d891271f04450888f1a7e224a56cc1bd038a3b8a4b7c4e319023c7c3f248879ee60c123f3c49b097504d62a581348f87337c69c839b1a851ede4668255107509761ef85d70c55042e2f5810b12ae144446d825d1e5a40c2098cd4102623262336c96f116516e615784fc84bb255c08585b904121f0c336825d071a34f427180fd1e6a3d043fc87de8cdb042c4ab85110bd6236c69e838d0f861edc2cb89b1090222c404c866d1ca227a23dbc9570b7220ac08585110bd6236c69e84d7041239a40fb838d07b210fc69287b7110e0c0c068843f12be1f9c3bc4887841a082428882fb0cb702340d845b98216255c3e18fc309c6042c4ab85110602177c7e185eb11b634f44d88f4b1db20e34610842312be248418085e50bd6177c2ed84351f860f644158a5f19ea34946aa88090b5616e46ab88870cb634da560c38f07222e1466883ff199d2a2e5c38c1519a91fe65b487f894f7349467a82771855140e28880ef1f76075c281496f911220b474f8904910f356469483cf0f6d1ef62a8856f14f615923dbc91f21c622da389c20915163f2a37cc91f116e42e4418462b952e10622a4c55d1d2505560d386408217042c4ab827d02a9042e4ab854902aa0b3c30185eb02160fac4cd84db0bf51526085895702aa1be437a8e770c0617ac120822907b203440a58ea711e6116c49088a311121edc44f445b976e30bc5cc415592ae0554861810a887f116c315891882ab255c1c6810b0bd605544d88481087e165c300809913d234f4723866c82ab042c4ab84dd10560f641c6815512be34f422d85491cd21c4a2a4c45b160e17ac18085e50bb610d4389415592be20ac085895709ba0f642f588db0a0a16444b78091071a221c0aa8921079e350411d839d873a34da0aac38d09ba0f644158505110e17fc2f5830906021ef461385e50bb6178c65383b9124220741e78c2b15c605542a48bbc910f20ac450888f110e0f3c7ce89448e273f3c692443f92de358c21f903d040e1574389496f841a2b6221fc5ff06120c0407985e50bb6178c21f47bd86120c0407280f305a200823bcc45b0e632a1c56589608e27099c4b7462b87960f3c480445b879a0f3c47b443f8bd6358c2c98ca684bb1de4094410b96da042c1678e771ab61bd410682072012180c4ab85eb04ba040c5cb8ba109c603047448db506c6379c0dc822107ea26c446d841f0a8a10fc3e48bb716f62e6418887ba887f2d6456088dc84bb1f7c0858e770972255c28682cf1ab61bd480486030bd6236c6da81b51d4e153454d8b888217403c12e8957087e1ef41848303040e08341698021036e02242a185470bca06d427e85eb0bc6176c2a581cb09c620ac61e8fd5071a042c3158d3d08b5042e0fb8f0d11b6042c38987311c7a1f3c3ec87d3079e3e623dec957087e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x327c40240e9847e085404d83450a1a0cfc06c82490466091418380e90a7e1b562a190c08a7f14c4136cf170a9903a630981930a1a034c2ec84bb078a349c5b987a1025209b429f85bf08ee1b540748de50e8a1d3431387110cda10cc7ac840d0dfe24fa36ac93d1022233444f883b04ba283229fc4230b3a18640aa80e91bca1c2c3a28f590c4e1bfc3368855127d0556480893d119a227c4ad8b45107503a64b089370dfe399a04dc245047e0cfc06c85fd01d2165404d86d502aa14fa36ac245047e03a404d8b4b0a7f091411f80e9013616541b8833f01b20c1c2ed90230b4e16fc29f861c8d6f169c2df90270b0d03a619f80e918920362074c33f01b217ac45082cf047e085435b8233130603a43178be518fa3a3c2d283450daa17f42c88f4b09c11ade11f88a1059e1b54122833f01b217f42f582f704ca31dc35b85a70b22236c2df861d1b16146235bc215059e17ac35b4c77847e228410a833f01b20d142eb8c77172e169c2c88bf098ef228436a823f042a17ac63b48a18bd60cfc06c88a10675324e0df81c10c4531d641487b510461f8c50688368dab0dac19f80d90bd622842d3833b214a1b52049c1bf0125228619f80d90bea2282624d0bd0da9228619f80d9068a228445584e297171efc1bd87ba970b14dc0bb4b798bb629125b2cb6518922e140978c7496d72dac5c5812d16f1321e6f38f42990317e41668021043e31e6093832e91a717ac303861511a5283e30480c4935b022464248a98bd603fc0758a0e906b16f412546b58a1e089e0448202844737b41e089ac8243081c2f588a9106a0484111822703721ad40b28dff018931ce2fe8e0497db08a45f640c58bf20b342f58aa7115204840e386db018a00841de84d4963f37b41e08b1e98d30abc5d54c3d92a6244c8728948978308a45e04c2f9c663fcc0674bc1841a081c2ff82cd0bd617e436d832f0aba0494700411b82362f047f98ff68a930f745b986e10a912eee16688a902422eec07284a1037e033a5bec5911162255a4fdcd2f041a081c1578bab1f8a2a7a2c0c5f9059a265c4bf8a470bd630ac5be85b1172617e430a85ff13f6160436d8cdb0082321a5bec59116fa01625bac21f16e927ee30a85910bfe117c4fd804111812fbe0e38bef1499162e2c8841f0b1530ae1668ea0984f16446be85b11a35305e523897f0c2a0b344cb86f5092e3de45fa821f15b130565f885b300d2092a5f8c41f0b0d2b665d58ad90651162603485911d42092c2eb85b30b112efe24089568c5718bc315802097772a9c2ff82cd0bd620d410f862f0db529ee0e3811c883b18bc53d85d91aa21074010821f023a2eae0df81c709f92e3e010841d112d2e262fb838b12d12df624084e6926740ac4994b7596ea379c2de84b9190d2dd6805824a96e314dc4254b6d8676175c83f4b698b4e1dea5accd8b0712188a588c0d90bd62c4250ec5a715a23b942eb8a1c9623169c2c88e85160e2c445a7c33b0bae2b447724b118902137a583d0bd09bd28b67dd86f50b22169c57180170036007c168855f1a3628b418285871afa18540ac824b1bce16f426f8be7190e42f420f4ae38dea16442d38ae3060a03cc07282671a352b8e2f1907e953f081c1578f271c0129ee252821f1d41296e2ff862f0042382c7e64a33859a3fea1dbd05b09760edc2b047038e063f02507c60907aa00824b7c49b122a416c6dd813a87ab184c1ea8e0b011237da483c5e71d42087c6b9450386e6140a455c591067e03642d385eb217a143446d834f06d60bf419d85d90bae12ec7118586914316442d38245111f120c2df46d5867e03641a28f8309c91b362838fa68bf717d47c1833a869f12045a7423d81b20dac1c48252821707340c640d981b217ec69e40d992ae17ec1c680c7068a03642cc9035141e08f444740d992ae17ec1c680c7068a0cd446c87df12be22ac42180d90a2208f485f85971f9e2c1c4b289090da61b54366875f1aee280c5a089390816042a06cc0c711560d143ef85fb11b20cd440e80d91f9e2c1c4b286d30daa1b343af8d77140624e4205834f021726b44a240d9818e0d143ef881d108622ac2fd88d9071a0cd42f585911142242403c834f128a22c417e890701b2248426b8a550216349c56c8bf0920f023c00048a18b221f7c40e88ab066a1204287834f128a106c3a8434f941a05a406c834f12421b4c26b86cd1aee24e211ec23d1ea9224e4dd882a911f28cc3ef47fd839a202a2fdc5fb0ffa17ac3018f4c8ffb17ec104821506d6166416082a50082255c13e808a8bf717ec3fe81790bd6180c417895e8ffb17ec3e0c36b0c0617ac2c88fbe8bf717ec2d4859106d6180c3e087e594de255a3e0c36b0bd6255c13e85911162031c11f821501a2257c490894512c6297c79d8dd28bf7031c1a2836b059e180c122823f0f82255c3f284d70bf640540f9c2f703e60e723f2c2cf06d633cc1ce47c186d6180c2f5859112ae3a9c2df46b79aca03fc5df90aa8b1f2e3c297cce10806339a1cec26905ed0d8647888dd081a238a17bca5b06c1026e1b8809a84bb2f340978b5083df1f943a841e98fb2246449e88cd201a2042085c9390fbe043c45540e19e224012063c0c712ae0384085837106e6185430981ef1c8e019c0f48203890236445b8875083d307bc12382350482042c1b883731c8e) (ReplayFast.packedGroup 6 0x135c1cf89488137097c04d825d01e600140aa809b04ba03dc12f80d1028a07ce61e80d2828b097412f809b01ee3e8c06980d1028a14a42828f7103e613fa0a2c43f028a0bcc4a584ad0e4a1c7c3a586270cda26ec169425f800a097c5bc900884bf026c12e80f7160e17ac29f825e85a7234440b893f1c9e228a12fc09b04ba03dc002852e84bb001412f82d3148e09740708fa30fc5097604d825f05a60b342fb8aa7000a291c1038dd90c2a1fa40fb8a9104d617f42f58f7b1182034c21f86f91f4609723f4c0050bfa25ba3f1c1f70867252413687310e9a244c3938db912590b4e12f82d301c210cc26f47b78f6e256a219c0050136097c16980e101a610fc1ec8a910a52141461f830503ee081c1068e69055e13ec20586f10df21de43a2874d0c4e1c44336843308ee07547fe46f992b6233441d893112b209541f48d2a81c3125c28380e114a90b4e0028a9104be1be40a282f301360f6406982d303ee1de43a2874d0c4e1d64393866d05ea3d9449b88331d3e22f20a2c90112b62334408889f127a20ec0a2893085a7001454883050bca178c16882d308460fe41e1802100ce023c02646f984be0014548809b09ba2524069839f9e720d4647f893b12a6103479b883900f2202a12fc00501360e7c12f8b07000a0e7c54885f70bd60cea12fcdd90c2a2a9c2fb82cd04be0d446a6425f859a097a1cfc39f000a173654890b716220c12297cb1114590e7e0028a9101360e7c24b8f7914aa1e845b98e0115c50e7e0028a91216e097e54885fd0bd60c141818207041a184c30a825f04ce214c1a8c5e10aba0f7425d425f8bb2175c25d8b730dc22b442c641498842382c6bf409b89ca026c29784e302923ff42948ee303e706fc2d8862283c717dc873832c82ab08241b8900905a2436204dc09b09c904de1cf858e8137138c7d1815501a20014297850d2046064c63a907101fe034c03480d1026e026c82381f3084612e42a58b7682ab00140aa82cd17da291a0aac50d2046001429781930b9a05542ed8c330daa2b3c5af41558b9a0834103852f0a1a408c2fe8915000a0c0c3098241040e064c5b9813b02522d7c43a83c51cd207dc0c9854b0dca078c742835118b605543fc87310e8a1d3c31387590d6619b417a825f06f60e5c2168281105117362869023000a14bc0c98305110e176c61986d50bba2d7a297c52f059a00142e682fb05f23f2c85b852e8b9b14bc0028a91216d14be271852f0a0e2dc2297c005201217ac29785cd17262db22e6c005201217ac5a7852f01d603fc317800520120c0430985a70b4b3b946df85868a7f17dc19d452f800a0c1480485eb169d126e1818613060a083410390090bd6126c0678a5a898b2e4c1ce44078b9a32d2000cc03188600021d6c7ef102e1fdc4018807103220442f882cb09123e4a183c82f12322404498895b12b224f42068a7f0ab21c9438f875f1b9615fc4358f5a85eb21fc44f8823112a2d0445342f3911a2434485891d123222dc1798dfb05962132179c88d123e20c474f88b684db23fc1e8891284bb24ec4898f9912a507ce1e681f30fde206440b88050fee201c2f885530596122c84c41f3839a01e425c8c1083d314341d641498a0a06d427f409b9022227c49e8a0d1199001619f80d9047e091400282fd0292026c8118599034e0a9204dc149000a0bf404d8245047e0cfc06c85fd068a17ac0f985f503d216646448f2483e70d142718149000a07a619f80d9096e408a0a4c00505ea08fc19f80d9068a09740a485a503d1052619f80d904ba034c002814901360bd417e80d10492091411f83450bd641c40f983d9087e33cc5cb856107ea373c242849d073a09ac63a826d0f9e1f747bf87d884db2d445e685f50bfa04cc2738ea7098a430429741f38bea034c0a480d109ae12546d381d91b9e07cc1358c750faa2d445e684d70bfa04cc5bf84b7157a2024297425d868a138c19f80d9000a052404d82fd049209141a285eb01fa139406985fd0a1a41cc40485ab04ba1ed43e587dd0fb21ecc03c83cd1e6e102c20690b10fa5097683880d3019612e41fc8b7b0b1e0e840e68133175e2d543ff40cb8a863cc2002c09b047e0854002837105ca434c1834005867e036404d8345000a138c5b780cb1f4e141427340cb867e03641a284e3019607a663984e681970d14273833f01b20d1412480d3087e138c211823f042a17d41ec82450ed225ec296859d06f243041368615011e0c1c0f482f305860f9437c8d8f0dfa101c06587cb0fba21543e940cb96ca0e84627812f18f5001619f80d9019617d46198da7067e0d1406c80cb0bea08fc04d853f18660bc410a8249046609142f59089000a1fa428a8f66800b135c0ec842301a600143ea88ff1276254c4a483cd081a2dac635813919c5001626b842304d617f46938d87096a185c40485ab0faa23fc49d8953081a001412e88388a7f12542fa85fd0bd60c1c6e78615097603a63d083b50ac1032e11f833f01b20d1406583730b4a1fa428a85db1ece346427240cb868a139404d833f01b2143406585291e222892065c50d067e0364069823f042a026c1248233048a17f41a285eb032603a42f285db05a20bc413780cb097630cc537880907f2349c2d5861d0a862d9429f8b4d17462fec5a981cd1826077483284011c5633a229fc7ef0fc6)) (q (ReplayFast.packedGroup 6 0x244002808f018e2094000837312fe081c0fb87f31a5e0b342f587ed09c600ec179895e811f000400280c50002038404787f3121d03860478091000203840fb80ef01ca308406989490ef21d1431387590cda254c17a88c91d3e20e2072c0e1041a00041b980fd01c903be07081f7011e024421980e10002023c27280ef041a0dcc072c5150cb50386047809100020dcc00283091f8603440f9408f80020dcc002808f059a2fb44bf408f8bd600041b98ca9000a140c047820d01c203f427187690a5a16b2070c51106e60c0c7ae85db1a31023e00280010a2217f41b985eb06120c0407c85db05a2088468c86d50c2e023c0d740918122255c0008373000a17ac2c88e57018a42dc5a78996818b0dcc4128712812300041b985eb0a22236a047d067052a092a01dc22312ad000601d800500020b3c804808f1466031a01dc08f0bd600041b58b7d0075023e0028001059e402437a820706d60e740028001059e40245ff823c807700040028091018e0b3c01d86f5040e40241b58bc1073900ee00080050dea081c16790091cee0dac1ce82f70076023c1ec85190122031c27183eb0aba18442a2814b1d0a0fe471c83c3045238ca048c03b011e14643088001000a1bd410382cf20120dac1ce86030bd6169c5ac8e84811f00ec0028001096e39da01dc0050bd6000416786f5040e40241b588db073900060478601000a000406382cd0bd6024401d809b01c237fc0728fbd043e0312072c2cd0bd62e4c4698b1e81c3001400080c7104a023c048849d12ae04c4741409b8bd6031c1668ded093a18046ec8a470c2a081c04d8dff07823c2204dc0c71bb21854523820d040e17e416685eb213604946348a488077001400080c70bf2023c30082cd0bd600ec07580ff0242052201dc005018e00ec0aa40918002023c00280c7104a026c553809101c21fb408d80e5026e05140fb82071cd204fc21982af1365051609b809b0236001400080c7011e209455382cd0bd625fc30a81e9043e31a40a2832d037a381c25241459dbe185430980910bb2354420586f1028a16a402c847712c6097c48441e9800a0004063897f011e026c61585d9023a18545d541378136046c07280050002031c412808f154e04dc1038ad1171d064e1f487bc826f026c08d80e5000a0004063808f154e0b342f5897f0c2a107208dc0050002031c412808f013603843f68aa701223764523861503ee081c09b8e69045204fc157811b1e1104fe20586f1028a1cc43a287590326259209bc0c71bb2291c114861513f6031a070c08f000203dc01d80e08137138c04780050002031c04d813f045204da0a2c901102220ec49889590f6e23ac03c83e9183904fe0478d7f000a000407580ff0242031c205897f026e07a423b89631212097c4af41378a0e125c56c41218a0e031c54f8c168137023c2838497000200ec25d84e51e222dcc4d9408f800a0004063813f011e0b340a2809b02423ef4072897f043e283a04dc00101360f643f68145000a031c412826b027e2e5c2128136828b000400280c7104a023c2fc809b027e2eec5cb8b93059a30ac133858b17262e5c13381450bc217e45f78127065904fe0028001018e2094523808f01362f0409f42d381ca031212ecc81018d05561668dd9148e182430a8207041a25ba04dc001011e135c4ab408f82aa023c0028001018e209404d80d112be0b4c490825d12962b0a0aac001011e05544af8005018e20940fb82d305e71cc43a2875904bb25944a28909081a064e7e78a0282ab000400280c7104a023c169815512fe064c0f483f908ee0972169c95f12120f34479425d9dbe09744b18965128a2424206825f9b1223ca12ec6f911d507a630985a900b1064e04d84b3000a0004063808f059a209475085d71d9231c45fa4155813603dc21a409b811e001400080c7104a291c04d813f9cd20f643f68423026f25944a28909081a3f3c696409b800a0004063808f148e3764412820d040e3d8c43a895709ba07a40c081931e1a139412086130b523a142a5881d12ca251448488a5169a103409f8406811f001400080c7104a023c0aa809b026217fc2f582ff0b22185c28c84e307b2151c761815911e604dc5db4155800a0004063808f02aa0d042714155800a0004063897f0c2a184c412808f07b2026c2ff82cd0bd604c427180e50c5e055413380211d26346c70588f312ae09741938235045e16c45db8bbd02ae2b0212eca7b0b623dc20aac4e302b2031c10f801f09c60394317897f0c26092c2d98bf0828b107c749409b800a00040638a47011e07dc62b408f800a000406385ff059a17ac01d80eb01fe18bc2c8809b011e0bfc3f2409b8bfe241a047c0050002031c4128591007603fc07b80eb0c5e0b340478fe5013635f461383271a3623cc11a8005018e209409885ff059a17ac5db8393098d026e1338588811f164400f821f182900ee00280c7104a37645238615040e08342a487e680030014000900905a200ec13782e480772da404d4001813617d42f585fb000214cc24e8621037e377c78e8faa80030514000809b0bd617ec0698949087e0d42000c145013617ac2fd800500023e8c3b485f50bfa17ac26d8f251726083401d8ca480033e8c04d85eb0bf60514069843f07b214b42fa809321820eb40478000828b026c2f585fb01a6) (ReplayFast.packedGroup 6 0xcd40f789570bee144c2f4800101ca0ddc1c38969065507be041895709b207ba196c3cd10a907be2fb85e903de0c24113c30701a507be00081ef0bee141c40a80d311fe0f3443484970a0e03442fe85e906ee089c6a8842112a6382c1618f33107107be00084d90bd2034c0f783090bee0c1e47f893b060e254a184c5f718120cea183c3cd1bca21543a2859d1b96187428d8b49125907be2fb85fd0bd229543d081ef05aa0e1c1da83071a9907be52a8b73092e141c1bb82271791020e0418093a09a255a041c33512ae03c418485fd0bee020c0f785e5012507be2f488b903dd020e0788ef701060c9e7e38092810703c403383d701050c2641c8957061217dc26c85e90002050c19d893b11fe21a44a981fd081a303c5cf87450b3a372c3ac861d1682146c5a488bc8613255c24b8b84860f25a42b043058bee0caa181c40b0ea10c062ce8c8285ff128436040f5841603d217ec36d128d03d603380f485eb317c4ab42f38906031207ac08501ea0f5c026411d87160472178c29d1c4a092a077c5d90bc203ba172c1d320010b7e2e98fe085a72da44ab42d18baa1fd2076c0ed1da503be0778ee48577081c7a482f6855f0db41318ed70546081c0428f4914ca3d4214ac59d0eb509f620d83af1af21784859425f8b4e1da212ec3d1095908f61c385f712d1089e2f4859120d20cea111c50b0b71085628787e0841b141c2804209859e2a12103c55d0831080e023901e83e73bdc61141ef80021e020f4c1830575079e25d804d1c2d078e206887282ab3134739414991ea23f20a2c2df1c15039e52a80e709c904fe2a585be8277037459b9044826f1cf421041358a622b1c2a641318ae224a2092cd431a8e10045d841238c2a0a92090c1531d89046e28284fc81ff17fc85540fd926224f44ad8b49120103e61da80c681ef22cc20688c281d71f4c20687ca81cb17f447240d9920224f4206895a818f079c4d4407980f2103444c40c58b222c5204dc7371ae9024604888910bde228a048c5f10be624d2047c5a70b2224ca02cc03b0b1e0e6c5db403b975e34ec5d6400180b20cfc000803b04fa20945ff895680b300ec06c90ad0076180c1b58001210609f402c8dd709c10166000803b06d617ac30190831f4a0b3c02c808f073a131400f83ea811f39dc11f821480b308f401dc0010076016406c89570b2e0dcc4bf82cd067e3d5411485d51d410166000868b0077000401d859700b2024404d80c701b217e4166833f000217ac523897f1856182430a821f163e023c7928b970189026e01d80d90122016419f800117762f042c0409180b200ec06c88250002024410689570b2e1ad2048c09b00b200ec06c897f12ae0364412800109c603cc048409b80b2000401d80d9104a0cfc6ec8a47041a255c048c6150b2e089a02cc03b01b20164048809b12fe031e11480d90bf20b3419f8c78813703fc075800101b217e441282cd067e17ac30483d504b9024602c8001007603642fc82cd067e17ac6ec8a4701363ac430482070e0604ea02cc05909ba00ec4ab40598076016406380010b2e139424085a91d090166063803b01b220940008513059a0cfc523897f01d603fc07b86090122175c07280f901fa165c2d480590902139207ec597106a379c3a886e108c503e610f8ec881cb03dc80540c78076036441280010a260cfc06380eb01fe03dc315820716e9031e01d80d9067e291c103820d00022094166862b0452048c61740c58092433a047c2d301b100ee000803b0b2e023c104837120120b9416086510bc60b4413786b70549023e01d808f059a0e2c0f140938bee3902048c2cd0002420c750821f1151023e04785eb0002165c0628b690122038404940c58bfa0392049c9491226034c49d8c5d12a5024604785f50002165c2fe85eb0a26420c3668495012603ac07f82f907aa373c04884b9190d024e04785f50126000401d84950a2603148638305040e0eda062c5f50b4e42dc24d84cd0c39023e04780c709bd023e000803b0a26023c07b87e7078a031c07c894912a6154c06240f98002165c2fe8a1d0269031e04780010b2e00ec2fe85eb0a1e12044d884dd018e14a461f8ffd1ee20c1410682970405031e240850f018e14c47b840c789ba17340638993190a109c00c8088818f13742f585fd136212042878597018e0ecc6ce8e4703461e4a063c42718b1023e27284e300760004240808f0002031c07f84b91359031e240850f0b2e431c3f383051d0a169c0f7403b8bfa00042f58345007608241b8859b05ca0b0484182a51d7233cc31a85be807717f400085eb018e165c01d80e58a12409430b403b80020d1401d80c701c20392077ca4504d503963ea893b1226202c80688c881c325ec29681b91115031e01d834509c500ee19f85fd000217ac01d85f509ae12544a485972106024c17882fd0bce3ac445c854f19560f1404880c58ac6254c3a288c9107230e444d40918abe296a01dc5fd0002420c17e834509ca1204455803b011f14a47fe81b51dc500ee27284811dee17f48418f6d10020f5c0444005802e0222000c001000a00ec37a820d040e0b3c804907d0c0617ac04880c7011e1b6c2ae8a32811f001401d82cf20121bd40008e7701a2081c827860306e617ac047809100021f0401d4091800200ec1678f28811f05e45f083068077))) (q (q (ReplayFast.packedGroup 6 0x33ac0f286a686570f745f384291cea315215ec1fd057a1592193c6051cd50af66268e6a8503093428f422582f60892113c12f026104de2ef85d50bfa180c15e838d1cda0914716410f914e0dec46a40ed8912037479f4009801203b440b800110e2253c08785a30655043e000813712c6253c0008227123a21c42fd82ef0d8a18e426b893501da205c2fd84dd0fb607340a0810f0b59089e4a7800110e220f407688170bf6089c17786c30d8a06ac39383270742073482882810fb6240c03984db190a34d449a432781da205c2fd82ef0d8a1a346c089030b2e143c2408b3a844f000409bc5af12b103b64a780ed11a2256409b85d31c7d04de4b180ed1e522342076c0ed001300244a740ed92c6000443885fb12b216bc73586bd0c4e20f4076813712c209541a8858a826f258c5c480ed92c6000443885fb12b216bc73586bd0c4e1b0c3a5883d114635c474f824d12c23b942a785648013258c09b836d00120de42cc80ed0a1e14c4168862081db089c45180ed0b4e25840008871026e180c2cc836d14de247400483790bf6240c29886210bb6172c1b18ed91162059c40b893f1eb6231c822422780120de42988f22826f0024468837b11463e8c4b140ed80120de42dc88d106f6228c7108962801316641138009123a03b42dc82c111a216fc24088ef0002240c43882bd0796167c40b8ed912b20f642108adb03ae0e8452e40ed844e03b41c4896281db16646f08009123a234409b81831db23d54160887112b210840eb80ed064e0f6452e83a115b51086160891d0bf641ec73d86bd0c4e21f412685011a8a07dc7758566826f002448e88170b12167c46840098b3217ec2f4850d1442234400088710012378476c85cd102d0026113800110e216642f4850d1442234416085bf0902240c15e8ed914de205c02d8935001224fc210854109ba04dc51244218b3217a42868a2111a2089c0008871058216fc2408903057a3b6440b8a6f00b624d4004893f217a258a004c169091639e436b87371aea13bc27989610a36102c0048962844f16642218817044e24742f4850d144223442f28871206a378c210893e8bcb234440b85fb0b9b173435e85a31cf517363138e7902ce05a449f84972092258a113c8ef0886205c2fd84a7000221c406e859f11a2089c57789e702b60412113c36d0c0603742cc85fb116226c449f890309120f2c09d8fed11461c7c1138e3b1b963dac4b0459f81ba17ec80386bd0d8a189c3938e7902ce05a449f8e8914fe24d2210cdb10841110e4ac83750b9a1664477844312060f344b18ca9209a1792221c5b10b660dd41218acd1a8a22bc2cf85e9088517364b185fd0b9917ee02c8001206517362cc82c10b7e120448188ef0b7223444ac83cd000221c42e68ed91c0617961ec8b048b9b0b1c40b89630ed2188c49a851b0a522d8c49f45b992c60e2484545ad9f46228a2d1c0d709ba1f6a2b3c6c30d8a1d2c3938a590acd162e41e825510e216bc7c68df91cd5162600088708b03029c707457180b242322b4c7ef01ba22322a4c05910c60cdc448454789f2107a29fc3a9085e2adc7d7807c8a5f3b6424140cf8bc2178c067450389723faa280c5991ed113fe000887689c3091c5dc856d045e2e6a1c1c2b908ea168c1c144c792a239ea262c6bf0e420ba42e388ec8967095470e8e7a895b32cc02f44a19e920da224ec133139110d602a807108d6390a12dc2a91d4507960e6825a836307942508267151e06c424e84350b2210cc00c80470086293c0d484ad0b62107c0dd800912ad12b62c884a51d09128624e8435094212962d38956894312840f28433008e010c5278266894310cc00c81b1093a10d42c8841f0b0e175c4b489568363079428b84330942010c02381b089430dbc133449d83ca10cc023804303a606a44e8835b04cd126e02c8f52887b0164819443582f239a2219c1e50002083a210c169146d10760fe841c852b12042878597052a16fa1a6c1fd058e095456588410e8a1d3c31386b321ae0d3220ec001108d0d1e000834688331ed412a87be8533010c578905d0532362a203c465085609421f5ca831c2212fc2388b671d79046e2a181b50235005600a90e087c32e0465e840119710f566128b57080230a21dbd0810f690ebe68384711a190eb65e58bc50802100c6ae4393a19600ea17fc2d905fd01661c980591f46257a1cfc5431dc50e4e02c894886e3083c81f843c827b120440040ed8b320dd426e81d7010e1204076813d19090dae31383518b3a3bf443e4345a0723b921a0ca5512250cfe40c80dd123d0cae48e80dd102d04de09b8f1086031cf474042fd82d2219217ac1691cf10b8e39e8ef6832707f40c9405985c601647d180011f1d0bce1e782f285c70bd4272805985fa3e8c02c84db05f901664798059124200041e7896310ee24e4180855105c63dd2193c7ed079e22bc3fd4307838e222a180c8f30ad224e217ec2f500b2137a179c3e90bde36e46e387250a361d54180861c844f0b5450241ef8de2277c230408399ee33e42008b9480b3137404181ef09b2255c06981590972055c160833507160fe471085b100b103d657f83e0810707bc19a895701063bdc07a832681070cd40f784d90106255c17e82c10bee0bcc1838a55044d0c1e0698b73060e141c24b8bc884c3098401041ef8106) (ReplayFast.packedGroup 6 0x322c0ac8b9b014e137c25e80031a0a00345508aa30446345468584cb0b6216f424183a11a1a343c68080c308ea0ab48098cb701e20354079820881e3145c0cc880881ab2e6c0538ef11f16079460c40bd8852120a001c003007a137a001c03d0176000c1ec40bb82b21772001c4bd01aa341c01e8b9b0006342c32c8c8b000e36546634007973600342278c1908763424096846b0756027c60d8429000e0fc4494863d07ce2a0c3748657022e104c05d80bd0be215642d0867c800f2e6c04f8025001a3982001c4bd01aa341c0068401000e331c0018c8b02961f12003c00d01aa341c25e86f71b4602ac200846701e2012401e8157000e040c37d819d0c8e3bd460c4007885203546838049007a003481783ed1a12001c533805f183218fc0da8e5b196e01f482b8183028e322a078c03d002903560248771007b00f46858267085203c426c80d484cf00f468584b91a0a088c253800d04ce13640ac8b9b0056272431f86eb210e0f4c68383a9059d099e01e8d0b0972341411184a7001a402c5cd802b139218f431f8a830dd6421c1e98d07001e0ea468486f1097a13440898c8a8447100c109ca191735035625c8d05001a10c460c8e5101aa2e6a078c4b91a0a00f468584a7001a03c46838a190de22e6c68484030056272421583a9042503c625c8d05007a342c25383fd074e1394078814b02ae05645a58c8b198e2e6c60c802b093a10c4109cc310c7d00f601e8482834309e4098412d8d363bd201ec5130852129c55184b9025a00f45f59082807b341450c8b9b001a2a845518cc7014e00f468a88090b6216f46878d01055a139425e84cb0742016c68684750342134465b90131915068617c819906b20dda096c4b91a0a28645cd84a702ae1364663803d07f2345201ec0a70056003402f863d0c7e2a0c375908707a6341c1d2800f07f612f42688657191500360068cc7025600f4685854b025a07620cfc27104ea09e467e81b119d504b60068cc7007a342c5508aa3025a067c0d08808825b00346638213025a2e6a109c03d1a160034663812b0bba28642a5831f017f3abc273403d844600f40958e510426341c0068cc7036e322c0dd8d0d097e02fc01e847702562a8c5cd8bc7025e31547668e290d12041426b88e0844702fc0068cc70256076205fc03d001a331c0ce8c55044602fc5cd42239cca00f2109c03d0256394401e8477001a331c0958aa115462e6c109822318aa3b34714859b04ce1bc422390a884cf38a476687490a39088e5cd800d017e331a109c17718aa04bc0d3c07b191505de1d88be6827310a41ec403d807a34140068cc70dca04e20b7c0a508f601f209cc03d1a0a2e6c000800d198e04ac4c5812d98aa02fe097812880f70ec426883f6807b04ac01e83fd0806341c40d8b9a807b306401e8b9b086202940068cc700f62ad4109403d9832398c00c803d017e33aa094c1b7191502fe21880a5048e340475286530e3a0fd4683846708f101ee234806583763432006c12b001a2e6c0328c8b025a402c62a4065801a2e6c017c2471a020e540e18d02801b072c02b8bdf0ece00bc02b81cb06a2343409c8c5517be02fc053812b1a0e01ec65b800d00c2129c25c8ee31a0a345401583a70002040439e80411832061c29f86ef1a1210a420f406180020412006c001038640840c180bf014e015c2818d051a2a0034094830b1f7205dc2718d07074e00ac0c181c31a0632dc1d78d0d014e013c0e584a7096e018460c81af034e14fc377837500ca34242148dbe80c3129c0c181c31a06341c053804f02de019401581c3014e088c31f80608447340c375908708522b5c0f8c3951a0105be683802b014e05ba006c0571a2a34146818cb7075e341c05f804f15422a8c25e84c909a6069c60c8041001a03fc57f801082df2754492407b80ae072c0de8bde805f015c0e583511a1a04e462a8bdf017e029c095816f183200940f8830b06460b5416b82cd0a06341411182fb1a0e0ebc0178053837a32da017c0251a1a029c0c3853f1a12059c68180251a1a013c017805300cb33f4158806480a701ac133805304e2343c03d82b91c950bee26881bd196e061c29f82cf8de23422111c0bf0a06341401280571a2a134437883f3037a342439e8cb7030614fa0f8c16f1832015c0e58351027231545ef80bf014e04ac0e181bd208e261c65b84bd1a0e0ebc0c3802f1a2a012425c8001020d00be65b8d031a1a069c68280490972041c17d82cf1f9233ac1d283b3005e0fb46848cfd0de613ac78986550aea10520d3c3a707da1bec3238c4682df178c2ed805703960d4409c8c5517be02fc053804f02562a845518041038606f465b816f208e261c0d38fb30972345441541a7875e341c25e806d1a0601045508aa30306069c0d2800d03e200841d2822307da38d472182ab057234044d38d0e84472a845518bc71a2a1dcc227852e801b341c0368cfd05621a0484e8e7f001e003471a86ab0eca0fb41388bc70ee634520b7c1bd196e01b40e18d030082343405f830b05aa0b5c1668fc7024e040408383a50306088c25c844319fa0ac41a58065117613ac68483b91a0e0ebc68a863680cb0d2c036806502dd110e13382870516092a210cd01198e0e5468143a1899e429a1c6c18b12863f6a1a8c1c517bd07960358b9b009e3a7472d80251a02)) (q (ReplayFast.packedGroup 6 0x306c5f48cc7031616020bbc151017505be22584830a1a0f62081cd0b014a000c62a802d020605dc25e81871a0e05bc68286e50bba003c66381511a12322c2168fdb13a601f20b7c46702dd061e052800318aa00b400684d11916051c05a86691cb637f4422807d01c6341421484a7007e1faa0bbcd0b014a000c62a802d02ee341c3788d09085a119403e86530e3a11f20bbcd0b00063154016846702ee34140b7c43107fa05ba0bbcd0b0206000c62a800d0dca331c0bb8d09085a235a0bbc00318aa040c2ee8151191602d43728cc7007e00b400683b306560f7c32684a70af9040e685800318aa00b40068b9b12ee34140bb8ef501e618f43238429085a1c74684800f0de2341c0c38d0d0382388c65b84e90205061e006847f07d604a466341779a1600345cd89771a0a02945e38a6b1a122ae43268e3713be051e0018c55001a12f42688fdd191504e65cd8ceb001a28ac680400f94d6003c685812d88760124078cbe9198d003e0078b9b01e213642ee400f814a04b4683800318aa00b425e800d0dee017c332863f1cb6003c65b81891d6a01f42538138801f12f41d98d07025a0294006800318aa00b402f86470e3a119c31e8e1107da003c018800d0dee368c23390571d7a32dc68685250a8d03c65338c19025a0ecc6838467097a00fc03483db0852000c62a800d0dca05446638c8b1cea03c4324412d876611dc25e800318aa2f1c01f8e710dca177426c83db1832331c0a884291cea322c3268e371fb5045e0018c55001a3f7433481b51cb639d46634103800631540c480b70c7a05340b640c18006315465b818917360034682897717d2342a05dc00318aa003405d842911ad02ee64580bb0006315400680c11a0a030e21788d6818312f464589df1a0e40a480e40bb80063154050800d071901860018c550882030460c864d0c9e38dc34b80bb196e01840de86f1191612f47ed40bb801a2e42030c1c100c102567ed8c8a80c3341c0018c55001a018468640499a0e2a84551804901762e6c81484831a1a025460c8039011a3b644e240bb8092341c0018c55001a015c05380bb0c7a190c34b80c30306062c60c9027212e13e468a8d0d07d600c205dc00317ba3152024cd070396000c62a800d196e02dc0c280491736009c05381030d2a1a4c3678e1b00be05b405d8d148207072c68380491736029c0018c55196e0614061c00d039d012665b80032052120c68685450092306401c8f6f011503060018c550852110473a8c18817713a46c24095812a152c66340958006315400680a10316073c34a8e3700c306f4012404980063154016806b08e2015400680b70312152c66380a117222314707869304e2386c0b6816b09d20d24127841f152e33f201ec4bf006306f46454025991602d475e4007939202542034003800e000c0bb8d048007000c50c8b9b00923064012809f001a00f4685854b0a8a15046638d0d00c2342423683a9085e02ec65b803101861c12018c0c11a1200c45508aa30822104c2748181037e340c1ca8d010b6a33fc1ad85ba81871b3c49440bb830e14fa030c003000e00c437884db09ae018201ec00714322e6c01e846908ca343483a8d088093000c0188a19173600345508aa31bce2d2c2cd804919d600a405d8d0b0a9615042208ec3198e34346848293051a029c23680711a0233f415386a68177000c0188b4b0a1e379c00384770176135c25c8ca2817711dc00180311696143c6f3800714322e6c05d8d050a3a00f423490751a1902ee0208771000d012600180311696143c6f38aa115461972003ca191736341c0038d0b178e119c055803d1a0a12e4024842908f2030c38c4049807a34140558031001a27d48018c1907663bd46848647085a08b2003cd07000628642a58541198e343405d8d05097201240a58c8b097e001c1ec40498062425c60c84b90092000c2a08d0d0a96331c2a2800d18a22214081843b196e418c684818709d61ec205dc0030a96331c2a08d0d14322e6c05383af1a0e00341ff802b00be18f470883eb124a322c25e814b208e3e8c3e4403d8062003401e89c9012a0942018c00d030600c460c819d198e02ec68281171a1602bc0e786950d9e27241094117806230640d280030a222a845518808817700c460c819d198e069402081830006045c2278e27017600345508aa3014e073c34a86970d9e04b467582311a021df4761412d8ee6113c5508aa305220a2c14c8d0119fa0ebc5b04117822e02ee05d8b9a822f00c460c819d198e000c00681831a1602bc0e786950d9e06945508aa3022e416467584571e95045e02b8031183206740a380028063000c0c180311a0a045c5cd812d198e06640a3809f001a220477a4199833e32dc0cc80311a0a000c5508aa309723b0c22683d8833f04b466381171736009404f80311a0a01cc0018511030600340b38b91035e1a5434983730d9e38dc72d8ef500fa10a40a38003001a12e42a08be3200634340a583b11916341c05c8ebc828f37547818bc6825b074c0014117806202ec68241139a1e0ab46804031800628640188183001a2e6c4bb8d0b0a96331c46285bd033e3402079cef5013e25ca031cb9b001a018a078ce1115060fb4007811281ab02bc00687750e31030e5cd800d0ee900f6214843116963062001c8e7007a365466384e70296) (q (ReplayFast.packedGroup 6 0x284071403180a634140028d09000631540068aa1154602ec0618c190062029c0568b9b1a0200e43be80c11d8500c601880bb0a8a01f40018c5500a6341401a80051a12003c2368071001a2a8405a884f0092103c0c18c19097a12fc68383f3003a00641dd8bc30116325c044403d9dd200f404a40d5814e02b409640bb80a634140028d09000631540068aa1154606f42418c8b016a012460c84510176029c0568b9b1a0216ec060c2c10336391a05dc00318aa02d403e80051a12003c2368071001a103c25e84bf07f2341a050ceb31dcd00be00784bf005d025e01c81db000a342411c8ceb03be33f41438ad304d210a42ba841280fb16f42d8811280a7014c645800318aa003c05d8fdb1c6e1a5403e800d0142025c0e740a1801e014c64580bb0006315405a80051a1211b4038800d081e3b040508d0118320b043b940bb897a12fc05240539e16014c5cd800318aa00146848c0d001d02964ef8d0680fb000c62a81830316425c60c4049885e2272007cd0d1536003c0248bc7048e34041ca81c71a0501260078d0d000a342454d8d07075611ac02a8071000631545508aa30a82120c21480491a2a16f42d88d011a1e02b41568e9d0caa396c2098e750aea33fc60c80391d720a34044817904d501266868541090610a40028d091536341c1d5846b00063154225844f1832062c73a86490dd2104c02481770bb901260028aa1154616f42d88809027233fc02582890865003e006800318aa34340078b9b004e029c02f863d029a2a0c0028d091536341c235805500e2012464580b5022218cc0e081c7196e340c1c0816a80930714686400f8006315400781850149003e02480611832342c057800f1536341c0e5807d014b070465b407d8bba054401f800302ce01f44fa808d1d52217203ec00318aa322c05a80051a1211ac02a845500fa071c68184210d02037c67e407d82ce000c0d6836f038e340c19480d30ce901860018c550316040a024c00f0bba05440028d090a82120c22780ba801f00146848a9b1a0e0eac2358d0500c20fbc052800f014e02b468085b509c1003e0028d091536341c23583ab001e341403e80490cd2000c62a805500e2003474e81c5191602d408881c706fe340a05dc0bb183102960028d091536341c23583ab001e341403e80490e2e342c0578e8680fb34140028d091536341c235800318aa00342a08d0b015e10ac003847917361c5c38d8e5b0d2e39d460c8ead1809018600780051a122a6c68383ab08d61bcc71a87190092150468580af085611e2024c655000a34240308d0b090610a4024841080c3195475b804989d2034c29d400f9536341c0028d090006315425e84cd205e067c6454005801e001460c807d198e000c62a818b02060184024400f80fa331c0028c1900063154050800d0de212f4268838d1915001606084411a1604a42248447001e34140068aa1154603540c1800501e618f44e48b9b2152391a002c005014904a600290751a0d035603e8cc7015e00340ce81ce800b01f466380c10882342c214800f1a0a04a465b806d03ca07c406a81c71a060ae415882ab1a1e34042c28287000a09a20f8c00300fa331c0948cb700da035406084411a16111c214800f1a0a2b340d6836f03ca071c68182b90562343c2c2826a83cb0ff42338055015e1c1a094c1c101ab03042208d0b001e34141fe846700fa331c0578429000631540068d0d033a073c23c81850e3232dc71a803d043103060608d0b00fa331c0078d050006315406a8129097a132c2668d071916119c1fe8925033f36947ed4129814a04a45cd89c5030600e40608d0b08ce015406a807d198e02bc0018c55038232dc05b81c71a061a0467e8ad303e104a60608d0b08ce003c68283a700aa04a406a851b00fa331c057800318aa00d4205800d1392272c31e8e11029a08642f781c1196e01b405b81850cc205b40b586251ada122c163855b1b91035603e8cc70182342c057800f1a0a0034686819d039e060c4e28b9b0806035423f419d8d2203cc052869101e604a4006800f1a0a1a5436789c91736343403e8cc707d600be0178c8a8253003c68283fd0149030603e8cc714d6012203ec07d183203042208be88183342c0ce80a50252067c006800f1a0a03045cd89c90c7a2a0c0d2cebd00c9067e0018c55016a04a20cec00f1a0a0034079863d13922e6c060c15f018103ce25e800f1a0a38445418219028e341a060c07d1ca2306203ec00f00063154060807d01e602f605e810281e7057c2a58ecf17d101f60018c5500fa02f60c481b5196d01f65cd809f000631540078d05006a0034081854b00fa345405e80f280fb040c060800318aa003c682803517d210a403e89d3028d0306007800318aa06d465b81890206066406086f11a290306001800f18aa06d465b8189020606645cd8d05006a00340798429018106662a5815f09c904b65cd82471a0102963788d06801f000c62a800d088a306400786f11a0e04b46858103014a062c66386e517362f1c256863d036e322c1f58064825b111460c800f0de204b20c3c3751f6105be5cd816f19d600342de84810b62340468780a9055a08c432286bb1c920afc60c8271161505be027800318aa00345508aa3009616f424085b10b6e34040b783dd1c4e343c30b82ad0766341c57884731832) (ReplayFast.packedGroup 6 0x215c45688dd11c6035c03a412590020db40098319024a12e401c8318824b0d8445688e3024305a465d410f8c2618244d181d900b6004c090810f13ea022c4e280190a960fec08dcbb71055043e30986091346048400981b9052607641b686150c82016c17183fb1ca2109c09483c5212e046c25c882b06323a6400481251716043c06b886d0f9a218a094c6130c12268c4c981d88243184c30489a3037206dc0ec834702422d2c4fa830f04663afa090c6130c12268c0ec811b8c2618244d181b50a1a1904171854b0a863b8c4008427010a0a3428e81b71f8e06e425c84b103e6087c19981f4822f14c48609000822739e40c28e7a8223277405880a316b9040e2cb834e81e7004451d40f180b23eda075c0591fe9039e02c8f1481c701647a340df80b239f206ac12109cd033601486a68193070406640c381ba12240b48bf7165e28fa060c52f1e0101de02c8ade80eb10340b48e7b0d861af4362875f1b96189c3468d7509e227040c885c30922124c12b825900ee01d42bc8475064102fe06880dd068102f60fe8553058e0954735885f10821b0c35e803503561d7c313827f1fd215ec2bf887d0146062421782b908de393205dc25500b239ec259836b0d7902de6008c9d1fbd02be05f81d8813b02bc04e85b11ff902be294862321764292052c73d09ba0422050c4970235027629481b50372203c8244097925625344dd40958a1e325a03ec5f301d901ee7cf894480cb2064403840d0ffd018e07587dc80c30cdc453405f92ca2424206894480a715a4423403d8bde24e201cc3d507c2062474c4011802200f401c40499ec20da201ec17f061900e601e80390b2e1424024845f08b201143a88e1f0ba22ac2024c509102a2efa01ec0110c0214242cb8053082e0d5427c8049007a005c0e384a080930d542ed81c706d100f6284859700221804029835509f200f430785d31b5100f61e086010a12165c0298355077e13e420b8f850bce3d24284803d0a4e3bcc4ab403d807a22e41eb8041190a039a01ec52b1292239c4348953122643945089084802300e4008841b0a12165c024803d077e017c307835300c214dc20d85970b522efc2df40619dbe1804134824515fe14dc0e285351e9d017e008841b0a12165c024803d0c020b7c30b40538bd6396201ec601007a13f2024c60106b613e430b85eb06a900f61aa85d11cb100462cb85090c0200f430b835706a60d6c4fb84970946012475d846100220f7a024c5090072165c01e8f850c02185c1ad835306ae02243a88011802e16c44fb85e11556004201ec5090ba22ff201cc03906da165c28486010c2e0db416f403980721424300836d0b2e3c1c27d403984fa19441aa403188ee3622013c12b0025009682380c902e5004e000849a801f007c00c820e801b40645dc40079bde2c8c74f40058a160892001c0071736003c0028d0900e2000c62a800d0026341401284bd0062343423680270806342c2688c8b016a01f42de840f01523402013c025000631540038b9b004e003c0a38da30c86018a012c3f9001d004e0078013097a277a009c00318aa001c5cd8027001e00340098d0b015600943b68146804b277c0074013800e004c0b784828027003c21481a715462a840098c19000e2e6c04f800318aa009c00681171fba32dc33481892125004e22780450071001e0098007198e000c62a815f1ca202f460c4013800e331c001854b02be1b945f484e71d620662007c007198e06dc6838007198e322c009800f000a342468380250cd2195445f80311a1a13ac65b8007036a331a018c0070376331a017c35f04dd0096645800318aa00347ee4013897e0192007cc8b001e342c214800701e1003e21480051a12001c663842d08563064682804513ea06540c18cb70006315405a8007198e0014684800f0cd2386c0b684eb00c9003e0018c55016a341c0038cc7001a0692003c00318aa003400780131a1601840578c19000e3414018842913ea060c0e786951c6e00f4683802f004900f600980611832001c6828031085201147134031800e34140188c8b007a01ec017c01300c23064683802f1dd22f1a017c0051a120eac3678e350026342c057800318aa00347f7802f1fae2e6a01ec0131a1602bc0028d090e323662018c00318aa02d40038d050026003c68580af000a3424236800d08fa1c6471b8fdb1d7a12f405240078026018460c800f1a1602bc0028d0908da000c62a800d075210ac0038b9b00620ff468383f9028e19c438e8d988063000401a83c5015e11e438c871b0dda1a5c1e981cf01ba060c60288508027014c68280051a12000c62a800d0026030c60c4013806201f4029800f000a34240018c550026341c06a843500be38dc01e8d14802700c403e80051a12014c68283a90006315401a800f08da01c40068aa11546012425e84d1028e322c3348da300a202d432a809d00263b040538d01012e2e6a02fc07d000631540298d05006a0014684800d01aa10d471a86cf00be40bc0178b9a80930fcc1dd8019003a114c01c84510c2e066c5e18a21011100e6229848301162bc47a540318062001468480531a0a0ea4007800318aa32dc2758ee70d0a057455b8429085e0f2c60c8bd5173639444e29067179e120a018c00318aa014c6828035001e0014684800d006232dc05b818509d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b62067c17b03a61b22064c7950f4e021436b87370172031e3d280c1813a1eba05cc7a7012701b403889ff012502be3018d61145d026638886d6812713cc3cf848b09ae1e8a042cf0500d300043c84065817a02ea026c5971cdd011e073886c80832da482684d92112135c06781d900420d1c0098001092a410c65680690082312c45c90ad0846013466c806501ae0262020c01700b6011c02090ad056d01a62fa80010bfa17a403485e320aa135c010834700260764049808481330bf442440938bfa016c7f3808a810b229440540698bd212546e7904309ae00842fa80010bfa016c034851301c901a606781d9068e004c02d842319b216641b0806501d22f4c04288a513360322026c3470026076403180cf19b100d65ad88fe8043008426b8092804313640348021009a17e424a85e9013237cc06380f9077a135c057800117a609040ec85f900b209c4114823b065e000c26680350fae034c30e85b1176d00d65458cd5170e312c66680350ed502be11f8068813308fc02c8acf0db901a626c805b004201a402684950b320b0414e82a5015e181c25d84450132378409b40af8bf212542f48df315fe158400c83b51dee418404540698b3201a400b805b00823a34057406980d2016c0574069824e016c03484b9009a0c2c25e86030d3e1b7c341803700a2030400f83a51d16397c518867b1c2a02e4334862903ba077c3518b030d61030630080c1084e071c04c40c18bf2233a041c083172a100c67d40858ac2031c00b80f48043043c26b80f705b20b5c16a82cd009a016402d8495018203fc01084d9010a418425d84d10c2204041058e8b11ce033c72884831739040616a861105ae016c080823b04520ca41ae8f2a8203022c745408589b2021402682d501fe0b041014085859a0b642ef8e030201008604284d91d62008408083b91f5103fe18d84d720de255a060c0ff0182091411f85990bf2125416a85df009a016c2f486a1053903fe26c810f01ee0b6416b82d5059a013424a80851d62040407f86c88183136408782d905aa178c2ef804d0bf2016c24a85e90b320b0408c8e5105e20814060849f1b7a141c21140c18582166406085be82330b042cc86a10541043e2f485df00b612d4672408580b612542cd80851172011c74540f789ae16642ef89a309b20762026c0f7009902be2f48e5c809b013419280ae809b013405784951172136408784d70232271402288e7090617e402c8bb7063a13540dd80cf0b1d0466057805b131d043e2ca85ff134503fe0e08a4c8193394454540af89ae125405784cb0e7e255a057c04d015e0c8c26b85f90c42255a057c04d05ae0b6401084d70bc616542fc849509aa0ee42528586809b016c026826305ed013602680f70bfe37cc2fc80af0a2a141c06482ff041618ba057c05b0bd23ec2026c0f70bf2016c24a85e9009a03fc17f810f092a295475890610aaa0322026c4d901ee135c2ff8df30b2a016c24a88b902324184057804d1ca235a2026c8e7019e016c2ae804d024a0a7c1fa85bd0b1d04962ca8583050e223a08dc0a9055236ac12d411980b617a4087c4b51f6103de02d85e9096e3ec2067c7fd0fa902ce4348e6b119102966998d43072a335a050c9e313ca185a03fcef9127101d60aa8f7c80970f641ef80451ead00ee3dc84c70f7d00b630986091346185402d8641005a0c041fd402d8036184c30489a303b200b401d899309020f5c25c8d9d051a06d42c68897036e033a01dc03b05820024484895f11e60f3402d89bb0dfe24e201dc01b0b4e184c30489a301960762016c02d050a006c2c286130c12268c09f81d8805b00b401d8e51048e0a6a01dc129005a004c160829b088a06ec01d8233023500ee00d82c10536184c30489a3037206dc30a81d90aea1904125834706163c8c75f830f1d9a010408080b311e6016c13886150c262dec5de8b9907260eb415a804b0232232c12d869d133e394c35c803a809719a43378e530d7600ee0f082bf01622ea2016c0130036184c30489a303b209c414b828f05122b3c11f854b180e20ac2ba8bb707aa012c25c83b307ba3a64214802d00fe193432486cf0d4a08a400181e11a3e2e940f58d228037184c30489a303b2028430986091346006c01d81d90a962b3c14b8801047e004c02d83fb0c26082c74283dd0b522edc069403b8c2618244d181d90a8606e400d82970a962b3c4f486150c820294740836d003a060424c830f00763c8c1478ee080770d1c092401b8c2618244d181d9036a0e7c309860913460db40da81d90c2a190402d810f01ee04a440089e917e6004c18c807500760a1400d801907f6004c088c2470071006e0ec80131b2e006c48a80a507f600e61228bb68037004c00d801f02020fec0f3822b007100ee0ec8543036a2fcc138829b1c4a09bc00b801f1b2e06dc1fd8b99007641b41d68111055226ac72241298c2618244d1831e81ef184c30489a303b2152c309860913461b9408781b503b227a45f9880100b6072c4ef8125066a184c30483c506da1854320805b063201d407b8129128221943e980d71cf61b0c3a58de5127903de45e88d501ee1efc42480d7025a0fa4004412d897231b2094c169025204b403180d703c6216a096cb8319861004660412982d206347ff868710b6218c4398dcb166501d63cb87c711e2) (ReplayFast.packedGroup 6 0x5d44e183d903de117c4e383b308020f7c01f896682eb20ac201824712cd005e0c282710b7a005c039860d0c1617ac122822f048e05d42318189133a26244c8843101e10626415817707f23a520bac07302ee18342f4860b07b210a40f7845f132a2a3457a8aad0766027c013837d174218f431f89ed1c32396c73a8aed14c206e4584401780e620ac0bb860d0bd2182c1f28189013e0ffc20085bd16362a4c11783d909c6117c095837d076618f41ef8e19002e32c40ba418980e616f4415860d0bd2182c1228247131226741fe899107b2117c1d98ba112d6062c04041858c1a05dc30580730bd206141ec81ef0312064441581770bd615240c5c3e90bf5061603981770c1a182c0c2819303de062c0c441938bd21fb20c8c19104ee091455f4191848a2a020c5c18510560ffc8508277048e26020c4ca8d04ee2b220c2ca8904ee2b120bacab302ea38c45a14181941626240998a5682ef091c0bb801302ff091430685e90c1626242de8afb1056100c2008af315ea0f645358c2d08bd05ee2378c3682ef16cc3bd90d482eb2acc5a1856d165105ce4be89950ada26920b7c82b0bd2100c2008af5162e02041d98ba113d905b657d840115e905ae69e8aee80c3016403040af81a62912002c005015d0576434887d1191051e287813f8902045a09ac5a70a621872069c00101a621b40698001026a216c2fa88630012051c04b8856826b05747ec8f1881a73c642fa80d30a1e120409a40d39e3202742fa815d0b22175c2d385870de217dc7728d6f027e245c004814701a61fb41ec83e91a2e36e46af856b0e3e3cf40b58097111104fe2fa8f19013a245c0048147000217dc2f6889112620b142a886310e8a1c3409f88f882d7227c7bb893082bb17d42fb8f19028e027448b815d02d6002409c80010bda1204069816d079e426416288a7142222420b6c89f126224f402382c500fa246c40887771d3600ea0b5c00102d505762fa8147000205740b5c86310da21cc508885682bb17dc0a385f502ba229c448889f1422220a0aecf19013a002409c85f5122e051c79e871f0fda12a20aac23f02c9053609784c2828f3c6404e80010bee17d42e585fd00122434430890b111a24642a88c0b0e8a1af40a38f211db241ac46f89bb191e23da0a3c0091e32027448685f7111a17d4485800110c224642a88c0b0e8a20c40fe8a86828b04e400441378bae176c09b413f922e242c448892712620b1479e873b191a1af438f8737078a12ac06880dd100a19dc2a48f7d106504e62a8855912b504de50286191411040605a8100825b00042fe81450849012e437804a817b3c3c7358878814b1f0c052838f0722334205dc0bb00d301a405e412980d2209a093c0692081033603480cc824b01a4709412180d2155a08cc0690391043e03486a6820301a476040ff80d23a5a07cc0690c5103de034862481eb01a432f40ed80d23a72074c0691c85039e034862c81cb01a472240e380d237a206dc905105a095445940cf89ca008427340c99af6035c063c4dd007503062f78192817307f4777409381b61312038c07104ee09e455d407194f209d453e406f8bd2138a036c047079e15c2035cdc1113d01964af809d1291018e3f6836f0a2203ec48c890101b224f476389110e4a059c387843700e6074c0d7403b80021ee43ef87d5013a1f4c3ec80650076169c12f8fa30fa21eec004855118161d14160804d0f8e26ec3e5403b80ca166401d87b30faa1f643ef809d0fa600043dc87dd0aa601ac3dd80630a1e120410a80090be2045c07682d100361f3a031c0630fbe1f5404e87cb00021ee403587bb058a1f643e985ed0bea1f44004848b0f121f1a031c7df0faa0274031806b068e00ec3d987d300021ee407184230a6218841c481bf02421efa035c7d51f461f7a032c0690faa1f643ef80010f72038c3c287b5076e01ac3ee855310261eec21c80650f7d01ae3ea8001076e1f643ef809d0fa61ee412f80b90fa208f424587bb058a17cc53b800880771f543ec87df013a1f4c00087b901c601bc3da83b700761f2c0388591012500ee00087d500de0edc28887df0f72038c01d80b906de01b40d8806a81731f7c3ea809d0fa6097c3e8848b00020edc3ec87b901c61efc1638e6b0b92002201dc069000201bc1db87b50fb21ee407187850fba03ec3df8419017a0c9c1cb803a80e300043ea806f076e1ed43ec87df013a1f4c3dc80e30f9601c4049c7dd012603ec3df40939cd637e45a0407180de1ed43ea87d90fbe02743e980010f72097c3e8848b00e20c243dd808585b60022038c7df0b4e1f2c00087d500de0edc3ec809d0bd2173c3e78ee50b0e0f4471181b1151101be3ef85fd0faa16644d18ed90b9601bc52287d50fb21f3c3e583d10fbe0274031842307b22c62037c5fd1db2166404e8481010e334c4f4824280db08f446d8347150101ae1b78517057605d44aa40698f4e031c037878b00da01ac04987390d1e063c0e6878709ba1e7c50a806880df01b403887a70a2201bc3568dcb0c4e1d6406080850f4a1e544ff836f0f3e17a446d87a9137e1eaa037c0b90f1a01ac03787a904fe01a205cc0b9018303043d340b981921e74038806b0f4a02e439a870f0f5210dc1e687988193032430187a700d601bc04387a9019e1e9405c87350ebe26fc3d58263136a)) (q (ReplayFast.packedGroup 6 0xaa027c01d0a8600ae0e3808c805320ac00e8401005212042a18a69002e2b9400e81c7072a2c3a014c5e910561004214801d002e137c27384cd025600a45728a1f00562cd41d98a6310de27340d08a92805720ac200860b0bd2183400e840b08be01141ef801f002e427c0958107156608dc0e38b0e805300742f484df0a7200742e9860f1fc216c4227805d087600742f484e70256137c26684bd002a005c306860f0bd6071c0e081bb1f2a3e040b28cb3005200ac575823306862e8c3f88aa4805711ac0874029802e2b8459e8a1b14820ab42399012803b17a401580290ba2172c00e83d90902361c06a402b803a00a408f8081019a00ac41585e9090210fa015c081003a00a408f80ab0b9617a42e880d509be139c04184bd0256056c015804f002e294c4fc89d7015216c47ee8a711c6e0ab423a80e8805700a42f484e702b604ac040801d023e03340158017014e03d44f085b113e60ab423a810e81eb047c2f484e70256137c25e80290ba2172c06a808301020074027801717ba18f43678a831fba281c2d8814b144d033607a80cd08da29ac58c40cd8156297407a80cd0b622c82066c083142604cc00b8adb01520ab4066823f151103d60558a5d002e2b6c054804f162e16c42388b2102320ab471b80f50e82053c509809f097e04cc0ad8fdd13d5053e2f4815309c612f4291411f905600a4040801d0b9617a42e8811f1446020c06a81571659047e0558a6d0266005c57385b1168e0ab4054882b023e2c7401583ff021e2cb42378a6b1671047e00b8ae7055a17a41ec843b089e2ce40bd89ce8053053c0148081003a17a4415811f09020f6457983ff0ece2bd208fc5e9023e3b420a7c5e90052053c0b083d9036e05ce00b8adb02db0e6c52e4161803a00a400984810bd2047e08f84de829f01b4415402990560584036814f003a3b2c0408161005600a400b85e915aa16c458082ad08ea05b40958dd1030105b600b8ad50152043a0b0c14f1d96020400b860d0c1e17a4305816114162b545798c2d07620f6443789bd174210a454080a104f2089a0b0c081029e3b2c00b816115b60164509828305662aa20b0c14f1b0e3b2a014c82b002e17a45738afd004e00a4214806d163a30b41d8886f139e068454a406d8bd617a4036402995fa17a41ec8028829f020400e814f07f20584596402980522c720b0c5e91056137c0abc3ff09020f6458e414f829e282c040801d0bd2055c0b0882b09be0ffc24083d91425053e00e8157097e053c0b0c5e909be11dc2f485eb090220ac078833d0ae1055e00e808102ae17a426f41578bd212041ec882b0bd6152457983ff029f0fe457a40819342020400e815712da17a426f848107b226441fc8995097e053c014898882af02044d0801d0bd23b2c0ab848107b21fb44c84157905612f44b685e90bd6139c0958161131205b44ba8157090625ac2148fdd0cd2396c0b9806d132105ce00b89850bd230b41d8886f12ce3a944bc416d9312005c76e41618256014400b89850156056c4ba896b1fba38dc2d889a5029711d408c4081934200742f480810296138c25e84d109ce053e4ca847100aa005c4c285e90902152c1ec897513220e9c2d889a5023238d41f8823302e5052e0a980819312004c00b814f20f1007600e8161097a05b44b681851312004c040814b12d506261fe882a830b05b400e896d02a606220b6c161003a06140b681898c1a17a427381b70a9905b600e8161030a12f40c484d102a6052c415816d010227ba0c4c82b003a05840c284bd0b96174420084030312361c6a989ed02a602040b6418989a205fa0c2ca1f1d9620ac6c384031425058600e860d0bd20fe40b0896d09c630d426f4161905618342f484e309be15340a78a1f0802285a00ec5e9105600741fc8185031205b4271860d0bd205820c4c185003a18342f4898909c6058626f81610a99061600e80130c1a17a485a84de82ff2c5c58d8401132100762f4860b0c1a04347658a6b1b0e11643f6801c825f01644c441078466088402c8afa803b005c0868ecb07ea006400e801f1b0e12f458d899115b62c74234810701fe2aa4119822100b22bca083c5e90bd604ac097810713d505de00b909f016226120bac5e921222462084c5851dbd01c600b8071137226bc13989b4815717a42a58d9e813f17a427384e30a823b2a046c01715ba2c241ca8a60810717a40a984d109c5017600b80a9013e26e2014c5e90bd6011c2b883d101e1005e2d9822f048e005c0bb800907f205ca00bc01702ee0fe200bc5bd0476020c546822f155a07742f5824515ea009c0148017105605dc2f4860b16523a5405583d9002a017421484df0c7a18fc0988a831c321a644e38aed1be2298c58489ed18b2070c7fc8109032e285c5308a3d06220cc2041c2450476005c41581770bd2182c20083ff0b7a2a4c58d8afb030a0f6401384df085204c40ba8a6318b217ac57d802700ae18342f481d514d2153422e818b0306042200bc23b0b7a091c122822f02fe17a40bb84df04e2005c0ba808d030a20ac30685eb00b206246f38ed50106062c2a68047029e116c20e418b8a863f4a0c4c185105605dc2f485eb1942146c2b880470a92121c1e789d9087906160bb806e811b05dc306860b0de230b422c808d00320fea0bac82b02ee18342f4860b139a) (ReplayFast.packedGroup 6 0xa649d8003128a17f40198ed9005100ce49d800110ca0114461893d106e07f401988fb11c60f3401b8bd0808f000c71f4045800600a471f893c80870f34415403f80063e92019c03f1276230c02184dd0076000c4a28001004e00a42fe8c3b106e219449e81fd006639aa021c93b128a034c0148517027d00fe0018029116a24f2014c00110ca24ec0148009127a201c01b84dd09b600fc486882b124e07f48168097106e230c00f88fa807f201c01b802912761374486882b01ba0baa01bc00101bd00a6014803a80570f3c41540299056000c013893b100e00a4286802b01ae24f401b803f11f63cb44618e7b0d861d2c4dd8008807f00dc2cd893b005204ac4a29077005a085201bc93d100e00ac06b8027106e07f417780338d861d2c017ca87001100ae0008864805300044328029078a04ac403800103d2009c48681cd1e36024c33384af058a0b24339872902821a3c08581710cfe38dc7558e14805324f44038001004e04ac0f4890d020a24ec1e7902d18c2230c271807b068d007e0018094803b0e1c79185f70709005e2fb823d002b0e1c1c28f22801f00040234003802a003c00b824104920544009806f046a2c0400184d1005215b457a4017806e00bc00a800f002e174c2f4860b105616fc1208541143240a404f84df003a057c11a80671f7a007c1ef802b088200cc01f8a8100da2a22019c5cb0a662914213402b905617a41ef860d0c1e00ac305860d08c2003c7238539038e00cc0be8260806734f40b5806d1609007e0078015002e182c2df84771056015c30685cf0c1e17ac2e88009003e0f0c1e28033081206cc37e87470d7e255c73389b70712011c436817510f5007e00a8edb003e005c2e9860f0c161104152839d152e01c441c4037805e005400b860b008615042df402f801e00bc037881b1d9500be0078241046a092400a80170256019c01b802f14fa2a0454c89fd152a29d44ed82ad1b2e0c4423a8045149500de0ac800e805f003c0af802f001e019c0258033025608d4124882b002a172c30e85eb009e060c0758036808b02b40934037808a0054306860f0c162c045058afd15e602840018a57055a014423a8037016a0774056811901da03e433183c6809f003c2e580150c3a005c4e2804d12ad012e0078241049200542e5861d002e17a401f83d90ee2013476584de807f182c00b860f054a20ac022803f138601b44de4045802e2b6c0368ad4807f09e4421402f802a005c30585be8053003c00b80131ca22a0456a8003042e26f200ac0150492003a00ec00f02c63b4200ac01d0026003c0ac8029003a004c00a81d70c1e20ac036860d13a200bc2a68173006717a4847402f803a004c014801503ae1834307802b838206b200ac01d0026003c0338d970bd200742f58059002a014c2f5801d0bd2004c0148571066e011c41585cb09b6152443b82f3001100562f4801d0bd6005c01580151f0227841cd89d68057007400b8013001e019c415806d15b605b46cb800e805300742f58076803b007430685e90c1620ac2d8802915ea361c5798a6b08b20522014cafb1da204ac415800f0bd2015426f8151097a282c01483fd15e500a6007860d0c1e17a4305803f07be0e9450c8241046a028454080030066077405a8128803b16c4007860d003a2bd41fa8a9b0032365c2a6401d802e003c4158ad515f602c430685e900aa119c1fe8af307b21b94214854d14ae11f438a81c702422bba007c82b0052003c4c8801d00da262200ec029003a17a401589951056003c4c883fd133a150426f84cd12da16c44d28473002e261415684e7025612f4055815b12ea04044b5400f8052007400781c512d9003e2f483d9005200ac4ca8055002e2614017844f008a298c4ce83df02ee003c02582a9054e25f44c08233025e35ba025c9791332119400b89850096013c4c0905f0d760492027c01d0ba6183c7f08a96809709c4072400f8bd201141ef83d9002a00742f5823f001e08a44c48087051625f401381c71f0226044c6866b12d500be014810d0bd20f64214802b132a005c4c285cf0c1e182c2f589670146012c2df89a5009a10ec04f82ad08e6137c4cc858702562f5c25e8979202621bc11f800f045225c400f8989054225f40178a010435012e4b385e907b210a400b89850c1a183c30585b108be0ecc437804b12f22f5c15482a712fa04244c04029805600a2021c5e90996137a015ca9b003900a641585e9005210fc41585e907b20074814817e805320ac00e80170bd210a4014802b08060ffc5948add0a8216c426f8b31099a0ab450b8043151a2f5c4e3844100da2c9457a846f0156038c530404387fe01b411f8af4805720ac2f4801d002e05fc56d8b170a8202a42d884df09ce2c8425e84cd02560ab42398a13202628e4509801715b616c459082ad003a00ac54480e303762972015c01715b616c459082ad025602a42f485eb0056270c021804f04e2021c15f8efb0d7227ac3678aae809f010c0448e0d032e0552015c01715b62c841568c36805310a400e80170bd217ac0148add0056150422784e7138e04ac098827104f231fc546402b802e2b742f4860b0c1a0074594804f09be139c25e84cd0256285c015845f164a011423283df003e017407f8aac80bb08cc110805915e900ae2f484df097a2ca400e816f1b3e))) (q (q (ReplayFast.packedGroup 6 0x14c2ce8b9e80f30274014800300f216742d38009004a10347cd80838eba1c04449407b8b8e122c4318f87106501e603c8031004901e604e8029081a143400180091056362423b85310c4606e42a640718012000c4158d8908ee3712018c0030bfa16442d38071148a00242eb80d30b0e4334415840b0062360a038c07101a604d2038c5a70b2210a404e85fd14de01c430f8a35011101c62c88429013a02342d380030bae161c004840b09ba36bc00983471056362423b80c5048e388c5db406b86324332030c48b0002216c2fe8f910efe1b4c4168e03009e1ffc72788b280bf017c020882b00c2027412f876909ae038401480250b3a10fc42a8f9911ed018602f80411056135c49084db0076004c77f84fe80bf0104415805f0bfe164412f80df1086016c26b8097010601b4490881d005210fc27f80dd1fda1c94593800880bf00940fb80411056014c06f88430b32016c041802905820a74152824d00e6017c484806d1bc20132029c02503ee20ac000809d0ed2135c014859d00a6038421f885510b607f4416405390561da42ce84d7004a166402d8071087e24bc12685b3053901064158957000217d4434805303fa20e40208913079e2da40128539161a18741bc80cf001216744648e670e161d142058627013201ac73c405385a601ec0308029105600942a980530b32165c41c817911fe202c1e6807880a700944ab807b00c200a400088690bea20ac0048a870e9e1b1c029861f0b3a02b401f80d480a7009403d806100520004434882b019e014c06ac80b01aa038c06b84d90075038e000886900ee0bba03dc95700f62da4012407b80f6232204cc957000221a446482c70bfa0bd47ef880b1072015602a809880f7000443482c700ee33b2030c957000221a47c181150a6636dc012859d00c20de400488c9150e1d145cf8627081639e40b38b1280c30094000886900f6004465780611015037e0fe84fe81571c243a1875f0da602da04fc4c7072e0c9a04cc183119223fc4ab800110d2413418c80a701a6244c014848901be009420680ab06f2000c4ab800100ee17f42cc804510d2232416388ff04da21040fb82c1013e0a74039824d086e02640ae40df92d200240018d8d06f209345ed8c9110f9011e214840b081a00a46bf804681b316641608f2a81ab317448940cf803e0e244ab405f8aa6103459f83cd07c5007e160859906da020c0018603219a007c1c48367049a098c3f680251bca1d143ac805f140502b65cf840d11fd01861368867122500964b28953000221cc03080ad004a0e1c79180cf0a7a013a067c00110e601840568025070e00240018e210b3a3e7c49b883f018220aa012c00110e601840128819114e033c48f833f208a1b143938953013a374c01440cf92a6000443988a700c202b404e84d70a1a00a449b848b009e000c41f81450efd02b6000887311aa009440c8953013a00a4064809d005200044398025103202b448f402592a6074c0128905090214448004025819e23540008873000e009441f800303fa39ac361874b11260022067c9530a22013c07d8002819b164c21d8a50816b125c014401b9116137400d40b187161c8a035c1671bbe00a2032c5190089018e1a180ce80a3166c4064047841a295201bc511009d00962fe806e801f011c001400785c2126c00184dd0ae2001c17080ea800f136c069854905c220ac179843c8007257c00380b10076000443680031022035c0e6800f129201940148fff08722332003c0b10076000443680031022227c0038ae91261001e000886d00062044058803b113e0ce4362868d0d861d7c06b81cd129201943b484d70a5a00a40c6859d0b4e00dc2758c6f12b5000e00188cd00a2001c0bc80b1004a10e41a3402580ca000c4668051007e108c003817900c624c406c851106de02c401d800f060a227c0128c94800f000c03588cc800717f44a4806f129202d441d8949000221b4163834900ca000c86290db011a09ac28d842312b61edc06c81d301fa332c39c83990db23f7a001c3490162003c44f8347000e24c42fa825f04d61edc06c80031a41001e1bd883b069202c401d800110da001c6f7895b0d96022436885d7068902d6288848105c902c64a480b51202003c04e8029019a204426e891901a602c424488cd00d6035444f808d070e02ac4ad40d5819a2044000886d013a00a400784dd016a246424487ed0275033626e809d016a003c48c80cd00a203641b78511013a00a43f683d9084624443258d4a819b034c04e80b50bfa01bc3f683d90112036413587b7084634b205acc8f129102c6000886d123202b606980c280c70dbc28880670c0601b40278a4309ae018a035c95f06da180c000886d001e252404e801f219a01bc517802912022464069881112b6122406e80ab070e01aa055c6210c3e002428d859d188902a606e8a3e814f0c642cc808080a3164402889488147007c4ab40a183fa0bba04fc6110245000e001812c812f000c7cb40958006061a049c0031b79023600183088113000c19d4083800622c2040c0031cad01ee0018e0880e3000c678406f80063b62036c0031361019e00188da80bb000c4d340578006414a02ac0031875014e001901080a3000c7f1404f80063cb2025c00303d901160018616806f04148358013068e319a019c5a70c39) (ReplayFast.packedGroup 6 0x742fb8059001a137c01a84e50a26141c2ce834300523eb401040359c420e1c000802710562e2400e85f7001a00240128003119200d44898a111bd620cc43182ed100900d628985071e7200d2010c02500060cb401c401d803a29142fb8137003500762cc800d0bfa00742ed85f71e32006c067802506da27c43c1824d0006166400682c1105600842ce888e80433ce4497401d8b32003400e801b06da0b040678009004a000c09c882b0c3e167480b875300be0244025856e803b02c401280030012000400e80590b3200342fe8029008207dc0108c650b6216cc0288073009a11541e280451cce0c6446487450e9a05a4313868d01320e640c7404d80420004006801d00b2000c012804103ee31942d885b300a2317c02682491ca208d408e4021801a00740018025001200d41e28483004100d60148e671192202c47f874502d2103442a8dcb1ebd00862fe800d0b32008401a804d87f20132010c02100b60192026c82b00b2018c5db4035884601644e2800d049200d201cc001105a22cc01c885a8083232481d88688067232441c803910d1009e02f8002803f3c642ec8a72802f0024001800d0ab200042b1886910721d3c06080170d8e207c448401b804e009400d801f0082175c29b80328083010429b831280833b942c885a70b0e03cc2fe80410c3613dc02b4041801a00cc78c85071095007e00d8027004a169c2c8801f0112175c2d2401f8036009c01285a71db6164400680010bfa023c5b48a451e321e0c1bb801f192608745f381a903a2139200fc01b004e0094077800d0a4202ba00dc027004a006c00685fd058203140208a450bb2175c2fa8f191dca03347f385130512007a020c00d090500e60fe8e6b0d861af43af8627058e02da013c00d113600e40208027001a20e400186791d3d0106000800d10d100e600688c8804f20ac001800d008200240068039004e012e1f4892c8073024400180090b3200342fe80451136232416580390f1242bc1e788ff0a26244a01cc00d0b3224b4001800d1422122c01490691225009e048801b001a24b4464889b000200344348003001215641658319001a009c79e8f911f422f6485786bd0da61cbc3a983c50ae6434417480bf06f60bd401440278006002400082c1001a01dc2428559059635ac30a8ced03ee244c01383c5003f007c27240278dfe158a00fc4bb02b2056c125401b8002002400685fd042235bc0018551045e08a4415801b003e0a7430a805b012221a401382210096121449683e90ae61d4c3b782c7058a21fa013c001105621a42ec8f19004e0fa46cd40278aa215cc3a987470d7e399c1e284bb01a2232403b8e7a803f00c4012882b045208cc11782350012000c2a880011ade084400f878f108e21244108fd10be20b2c01c85f510c60fe41f4857319de347468f8ba70ea607fc0fc802704621d1c3b7863d0792123c07b40398bfa08840258485015500c66b78ee50abe088200fc00100060024006883903fa2a1c3a786c700ee02ca00dc003001a00042c8802510d2006c46482c700ee3e1a00dc5991072003604e801f00a617f4036813d000200344158031013a014c00f80030052009407088630916257443084dd0936143c1fc801b0bfa01b42408e510072068c80040318002007c070800d009a218a006c09d0052006c00f80e100c200c4419848b00a612040128003009a16cc4158079078a091c6f287450e9a1cac3938ec71062137425c803b020608bc00483f9001a17bc1f4814d1d3101e6415801f0902014c04e89931b5a0442026c01f00a6000c0128553052a01343a9859d001217bc2b7806987d220aa030c09d00a6007c07080250006000424d84dd1056245c4ae85708063000c029802500c200c41638f8680c307f47c480a08063007c240850f0062034c08b40319f46014c012800309ba00ec06b8d67003e21fc01f87ee803f006c0018053004a154c018809d005200043cd885b105a007c26b88f900c222cc06d806900b202ea034c8b3058e122c0fe8553111217cc7c8901b0d5e1b4c35e827b1fbe0e3c05e4061813a00a4018801f09ae23e4245801b105a000442d800300a600942a9877f0872222200fc003000200c442d801b105a07f43cd8053004a03c400f87ff001e22cc06d8069013d007e00088f710b6009452f88668037000c02980250aa600c404e8029000217f4037801b10b603c43ff801f0a5a23e403080d311ee030c03e88b3003a2222030c09d0052006c01885fd00de1ffc00080f110b6143402780c91165007e2fe806f013a006c01887ff000203c442d802900c20de400f88b302d235ec05480d7018e23da030c09d003600c40018053004a154c014862112f63c8c06988f911121434030401b80a617f403682150a6206e400d80d30c41014e2d3805301960852029c00300a63e8c0048551012e000412f8031013a00a442d88f9145e1ffc444848b11660b147c8816906f62fe2029c25f0062027401480030002014c03c885b11f20234416848b111207f400484dd212a00ec35e885880f3014c2868ddc80a7034c0a3809d04be245c01880030002216c47c808d105a02144444031806201e40698003013a00a40128553081a014c48b80830c3a146c27687330e0236844154083813a00a4012840d000616747cd80830011014e01280030ed2)) (q (ReplayFast.packedGroup 5 0x1b8a01fc6c30e9600be0178002806b001446c4031800a210c06f800280570014013800900d224e2010c4dd0039007e03484c0803b0074000800510ee248400f80eb0e3e1ca400186270d8e008446c8017001e210c01880a0804300340018027000a24e472a90071cf639ac01d881d01a207dc0fe88430ec60a045e7401f804e00146dc8938803b00140158920803300645d980211a9100660c4801f1769005e00c800d002e013a00cc01d02ce006401280cf00060db430180351a62093405189090aa62cfc006805f0ec243346fd809a806b00740b380030032009401a8041007e028c0138dfb1242242412e8dcd1ae901061b6860300810076067836d06ca09341b182c31c76000c00c80250aa6180c006805f0146433403f8dfb121210344744019819e00d41b682631af228a4502836505ba006406c820704090066131836d0c060a7c15782a300ba006400e4041a19a003200cc08b00323ed201fc0311241003e007800c80730d0c01d4037800a210a01ac037001900ce0fe8c53014100ae015800280633cbc43b4029800a21da010c4011055007e201882a803b13d4014401b8a5600a200bc505005100563008028801b00144ab400b8e8a059c31389c0800b00340008009000a006c005800300b221a441c81fd1e8a02ca008c8b310b60054416400b800a002c00685fd00a900160058183001a00fc0a180d30022029c0678005000600a431080250a36244c31d88fe8023002c006814306de00fc004800102f200442c880030102154400e80171225007600f885a802f0f445ed874d00be1c9c49140158aa20af2008c00b001a307a005c001001a21a4006800100ee007400a801b0016004400180090aa2007c00680171055007e41680b91111005e1e6883900ea226a005c01500360e24014801d0002005400d800d00160c4c31083550c462c3478c80250b3a16c42d58003002e0f1457c80350159005e00e80150036005c415400b804e002c00f851b00520cd400e8001002a00340048025000601ec41588690042303c6768745058a1cac6ed8890803f005400d800d0b22169c4b482530bae18541a38587048a007c6c280c48017070400a801b003a0034000800b0b4e25a401882530092176478c861504ca0dc401c400b8382007400080150036003401985db06d2002c6d98039838a00d418a889a8067070400a801b003a187c6e1859d0b6216ac30a8029003a00040068025000600cc01ac02110d100ce0568303173d008600181fd1071005601085fd0066024c5c4801d0bee000400a837680672e2400e85f700b2003471083870002009401980028043009c41586151712) (q (ReplayFast.packedGroup 4 0x2c0188bd0801700140058007121200742868599012a380c0128015081a16a40384017801e00d2005c00f0002001401488d900020014075800f000200742868007000a000c484804300160ddc4218067069a0092005c0050f5a000c0038909008620740138939058e002c2ba80091dda15445e88e67213207ec10087450e9e123c24686270dce1b1c073811310fa1aa454e83a28017003c2cc8003000e00144848043103a00740138939058e00942a9884103ee005c2ce800900e2399c02385770015005e1608b2b080a093405a829b169627d4187400f800200a40018017000a003c003881d1212010c010801a802f001400b8842803700ec00980d71d21001e003800c8033009c49c4007803a13740118005002e00dc003801d0a2600ac00180270076004c000887705c60064081859d062e024c0358009005a035c2a8803d0ade222c3a987570a361afc397801b1cf6007c45e4019802600ec240801d004e00fc03580d707f6318c6a784b9190a394400c403fa1922bda01bc1b9060d008e000801d09ba008a019c02b000a000c0138009007a1ef2011c0370052000c009803b000e001400485510066035c40e4007800a13fc006800700460104018803f1cd5010600780348047021c642801d004e166c289808703de00ac03780230dca) (ReplayFast.packedGroup 3 0x34003802b000a0074013800f00160de469e830b00b2000400482c1188201ac866839707f2000c01c8d328013007400085ff00d61434033800f0016001469e805906160de4015802705820fe4001803b06860754052400384e204ac0e6802d19ae334411f823304923314664811b171900060078005001634f402c830b09fe006400080070056000c42181fd002615d4004802f006600442e2874f00861cb43638bd105ce0e0c2e04013800a210c0128005001e13fc003800312122364021834c801700040028877002e007426e8013000e001400189090086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32316 : (runProg 6 (evenMask 217) (s32316,get4 s32316 0) p32316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h32 h64 h79 h84 h96 h108 h116 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s32316 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5013,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,Z6182,Z884,Z884⟩,⟨Z1825,Z6923,Z1825,Z1825⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z290,(R Z5430 u63 63),Z290,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z6362,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 Z2070 120),Z7204,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3446⟩,⟨⟨Z487,(R (R (R Z5741 u60 60) u114 114) u124 124),Z487,Z487⟩,⟨Z1336,Z6566,Z1336,Z1336⟩,⟨Z2346,Z7578,Z2346,Z2346⟩,Z3661⟩,⟨⟨(R Z650 u69 69),Z5982,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1564,Z6769,Z1564,Z1564⟩,Z2757,Z3875⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5206 u60 60) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z6216,(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6987,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u7 Z336 7),(R (R Z5498 u63 63) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,Z6410,Z1126,Z1126⟩,⟨(R u121 Z2125 121),Z7266,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3503⟩,⟨⟨Z529,(R (R (R Z5788 u60 60) u63 63) u124 124),Z529,Z529⟩,⟨Z1373,Z6626,Z1373,Z1373⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),Z7646,(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩,Z3708⟩,⟨⟨Z691,Z6018,Z691,Z691⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6813,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,Z2838,(R Z4595 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5309 u63 63),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6270,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1954,Z7060,Z1954,Z1954⟩,Z3353⟩,⟨⟨(R u65 Z418 65),Z5562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6456,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2210 u44 44),Z7377,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3566⟩,⟨⟨(R Z569 u44 44),(R (R Z5833 u60 60) u124 124),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1423,Z6680,Z1423,Z1423⟩,⟨(R u108 Z2485 108),Z7733,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3757⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6068,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1704 65),Z6857,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2941 57),(R Z4825 u63 63)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5380 u60 60) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1054,Z6322,Z1054,Z1054⟩,⟨Z1975,Z7129,Z1975,Z1975⟩,Z3413⟩,⟨⟨Z461,(R (R (R Z5678 u60 60) u100 100) u124 124),Z461,Z461⟩,⟨Z1288,Z6510,Z1288,Z1288⟩,⟨(R (R u108 Z2291 108) u124 124),Z7461,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3612⟩,⟨⟨(R u108 Z591 108),(R (R (R Z5864 u60 60) u115 115) u124 124),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1495,Z6732,Z1495,Z1495⟩,⟨(R (R Z2556 u114 114) u115 115),Z7809,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3808⟩,⟨⟨(R u1 Z823 1),Z6126,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u114 114),Z6894,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z2961 121),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5035 u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z6192,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6932,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5462 u60 60) u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1107,Z6370,Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z7210,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454⟩,⟨⟨Z491,(R (R (R Z5752 u60 60) u63 63) u124 124),Z491,Z491⟩,⟨Z1340,Z6574,Z1340,Z1340⟩,⟨(R u126 Z2382 126),Z7591,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3670⟩,⟨⟨Z657,Z5990,Z657,Z657⟩,⟨(R u79 Z1595 79),Z6784,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2767,(R (R Z4113 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5233 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6232,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1924,Z6996,Z1924,Z1924⟩,Z3319⟩,⟨⟨(R u7 Z340 7),(R Z5505 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z6418,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7293,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3521⟩,⟨⟨(R Z543 u67 67),(R Z5795 u63 63),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1388,Z6634,Z1388,Z1388⟩,⟨Z2430,Z7659,Z2430,Z2430⟩,Z3715⟩,⟨⟨Z699,Z6036,Z699,Z699⟩,⟨(R u1 Z1666 1),Z6824,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2877 u87 87) u103 103) u115 115),(R (R (R Z4687 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5338 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6292,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1960,Z7071,Z1960,Z1960⟩,Z3372⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5570 u48 48) u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),Z6466,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2219 108),Z7416,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3572⟩,⟨⟨Z575,(R (R (R (R Z5841 u48 48) u60 60) u114 114) u124 124),Z575,Z575⟩,⟨Z1447,Z6708,Z1447,Z1447⟩,⟨Z2495,Z7741,Z2495,Z2495⟩,Z3778⟩,⟨⟨(R u79 Z754 79),Z6076,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1715,Z6869,Z1715,Z1715⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4848 u63 63) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z5401 u48 48) u60 60) u124 124),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6330,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z7137,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3424⟩,⟨⟨Z472,(R (R (R Z5692 u48 48) u63 63) u100 100),Z472,Z472⟩,⟨(R (R Z1311 u30 30) u58 58),Z6524,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2295,Z7482,Z2295,Z2295⟩,Z3620⟩,⟨⟨Z609,Z5956,Z609,Z609⟩,⟨Z1499,Z6739,Z1499,Z1499⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7834,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R u65 Z847 65),Z6136,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z6900,Z1773,Z1773⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4950 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5045 u60 60) u114 114) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z6200,Z917,Z917⟩,⟨Z1893,Z6938,Z1893,Z1893⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z298 u69 69),(R (R Z5479 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,Z6380,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z7232,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3469⟩,⟨⟨(R Z514 u15 15),(R Z5770 u48 48),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1349,Z6584,Z1349,Z1349⟩,⟨(R u126 Z2390 126),Z7597,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3677⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5998,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1612 32),Z6794,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5275 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z6248,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1937,Z7043,Z1937,Z1937⟩,Z3323⟩,⟨⟨(R u7 Z344 7),Z5532,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z6428,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2164 108),Z7299,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3531⟩,⟨⟨Z549,(R (R (R Z5805 u60 60) u114 114) u124 124),Z549,Z549⟩,⟨Z1392,Z6650,Z1392,Z1392⟩,⟨(R u79 Z2437 79),Z7668,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3733⟩,⟨⟨Z703,Z6048,Z703,Z703⟩,⟨(R u65 Z1689 65),Z6839,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u116 Z2910 116) 120),Z4743⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5356 u48 48) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,Z6304,Z1027,Z1027⟩,⟨Z1965,Z7075,Z1965,Z1965⟩,Z3378⟩,⟨⟨Z440,(R (R (R Z5579 u60 60) u115 115) u124 124),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6484,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2224 108),Z7437,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3591⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5846 u48 48) u63 63) u115 115),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6717,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7754,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R u79 Z785 79),Z6092,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1729,Z6886,Z1729,Z1729⟩,(R u121 Z2952 121),(R (R Z4874 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5410 u60 60) u115 115) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z6346,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z7162,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3430⟩,⟨⟨Z479,(R (R (R Z5703 u60 60) u100 100) u124 124),Z479,Z479⟩,⟨Z1315,Z6536,Z1315,Z1315⟩,⟨(R (R Z2319 u46 46) u61 61),Z7522,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R Z625 u15 15),Z5966,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1544 126),Z6749,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2635 u52 52),Z3837⟩,⟨⟨(R u65 Z854 65),Z6160,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z6908,Z1791,Z1791⟩,(R u57 Z3033 57),(R Z4965 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5052 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z6208,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1903,Z6961,Z1903,Z1903⟩,Z3255⟩,⟨⟨(R u7 Z306 7),(R Z5490 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z6398,Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z7257,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3489⟩,⟨⟨(R Z519 u15 15),(R (R (R Z5777 u60 60) u114 114) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1364,Z6606,Z1364,Z1364⟩,⟨Z2396,Z7607,Z2396,Z2396⟩,Z3691⟩,⟨⟨Z684,Z6006,Z684,Z684⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6801,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z4507 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5296 u48 48) u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),Z6262,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7054,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3337⟩,⟨⟨(R u1 Z398 1),(R Z5550 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z6448,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),Z7355,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3547⟩,⟨⟨Z557,(R (R (R Z5816 u60 60) u63 63) u124 124),Z557,Z557⟩,⟨Z1397,Z6662,Z1397,Z1397⟩,⟨(R u79 Z2446 79),Z7698,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3741⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z6058,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1698 65),Z6847,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4797 u60 60) u124 124)⟩⟩,⟨⟨⟨Z152,Z5369,Z152,Z152⟩,⟨Z1041,Z6312,Z1041,Z1041⟩,⟨Z1971,Z7107,Z1971,Z1971⟩,Z3385⟩,⟨⟨Z453,(R (R (R Z5586 u60 60) u63 63) u124 124),Z453,Z453⟩,⟨(R u121 Z1277 121),Z6500,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2272 108),Z7447,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3596⟩,⟨⟨(R u108 Z587 108),(R (R (R (R Z5855 u60 60) u114 114) u115 115) u124 124),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1479,Z6723,Z1479,Z1479⟩,⟨(R u57 Z2518 57),Z7775,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z6112,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6890,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 Z2956 121),(R (R (R Z4892 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨Z267,Z5420,Z267,Z267⟩,⟨Z1088,Z6354,Z1088,Z1088⟩,⟨(R Z2052 u48 48),Z7193,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3439⟩,⟨⟨Z483,(R (R Z5723 u60 60) u124 124),Z483,Z483⟩,⟨Z1320,Z6548,Z1320,Z1320⟩,⟨Z2336,Z7541,Z2336,Z2336⟩,Z3649⟩,⟨⟨Z631,Z5974,Z631,Z631⟩,⟨Z1553,Z6756,Z1553,Z1553⟩,(R (R Z2740 u54 54) u61 61),Z3854⟩,⟨⟨Z871,Z6174,Z871,Z871⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),Z6912,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115)⟩,(R u121 Z3060 121),(R Z4978 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5019 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z6184,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,Z6924,Z1831,Z1831⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z291,(R (R (R Z5452 u60 60) u100 100) u124 124),Z291,Z291⟩,⟨Z1103,Z6364,Z1103,Z1103⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7205,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3447⟩,⟨⟨Z488,(R (R (R Z5745 u60 60) u115 115) u124 124),Z488,Z488⟩,⟨Z1337,Z6568,Z1337,Z1337⟩,⟨Z2347,Z7588,Z2347,Z2347⟩,Z3663⟩,⟨⟨Z652,Z5984,Z652,Z652⟩,⟨(R (R Z1579 u15 15) u63 63),Z6773,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,Z2758,Z3881⟩⟩,⟨⟨⟨Z35,(R (R Z5220 u60 60) u124 124),Z35,Z35⟩,⟨(R u84 Z997 84),Z6222,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6993,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5501 u60 60) u115 115) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,Z6412,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z7267,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨(R u79 Z531 79),(R Z5789 u48 48),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1379,Z6628,Z1379,Z1379⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z7647,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,Z3710⟩,⟨⟨Z692,Z6020,Z692,Z692⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6818,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4615 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5312 u60 60) u63 63) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),Z6272,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1956,Z7061,Z1956,Z1956⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R (R Z5564 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z6460,Z1235,Z1235⟩,⟨(R Z2213 u44 44),Z7383,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3568⟩,⟨⟨(R Z571 u44 44),(R Z5834 u63 63),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u84 Z1428 84),Z6686,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2487 108),Z7734,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3763⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6070,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1706,Z6858,Z1706,Z1706⟩,(R u57 Z2945 57),(R Z4841 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5388 u60 60) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,Z6324,Z1058,Z1058⟩,⟨Z1976,Z7130,Z1976,Z1976⟩,Z3415⟩,⟨⟨Z462,(R (R (R Z5685 u60 60) u100 100) u124 124),Z462,Z462⟩,⟨Z1290,Z6512,Z1290,Z1290⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z7462,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,Z3613⟩,⟨⟨(R u108 Z592 108),(R (R (R (R Z5868 u60 60) u63 63) u115 115) u124 124),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1496,Z6733,Z1496,Z1496⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7818,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u65 Z840 65),Z6130,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6895,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2962 121),(R (R Z4935 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5040 u48 48) u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z6194,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z6933,Z1871,Z1871⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5469,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1108,Z6372,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z7217,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3455⟩,⟨⟨Z492,(R (R Z5759 u60 60) u124 124),Z492,Z492⟩,⟨Z1341,Z6576,Z1341,Z1341⟩,⟨(R u126 Z2384 126),Z7592,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3671⟩,⟨⟨Z663,Z5992,Z663,Z663⟩,⟨(R u79 Z1598 79),Z6785,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2769,(R (R Z4115 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),Z6236,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1925,Z7001,Z1925,Z1925⟩,Z3320⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5508 u60 60) u63 63) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z6420,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7294,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3524⟩,⟨⟨Z546,(R Z5798 u48 48),Z546,Z546⟩,⟨Z1389,Z6636,Z1389,Z1389⟩,⟨(R u79 Z2431 79),Z7660,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3716⟩,⟨⟨Z700,Z6040,Z700,Z700⟩,⟨(R u1 Z1672 1),Z6831,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4715 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5352 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z6294,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1961,Z7072,Z1961,Z1961⟩,Z3373⟩,⟨⟨(R u65 Z430 65),(R (R Z5571 u48 48) u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z6468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2220 108),Z7428,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3574⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5842 u48 48) u63 63) u114 114),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1461,Z6713,Z1461,Z1461⟩,⟨(R u108 Z2498 108),Z7742,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3780⟩,⟨⟨Z758,Z6080,Z758,Z758⟩,⟨Z1723,Z6875,Z1723,Z1723⟩,(R u121 Z2949 121),(R (R Z4857 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5404 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6332,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z7146,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425⟩,⟨⟨Z476,(R (R (R (R Z5696 u60 60) u100 100) u114 114) u124 124),Z476,Z476⟩,⟨(R Z1312 u58 58),Z6530,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2310,Z7491,Z2310,Z2310⟩,Z3633⟩,⟨⟨(R Z620 u15 15),Z5958,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1533 126),Z6740,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2626,Z3830⟩,⟨⟨(R u65 Z849 65),Z6138,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z6903,Z1779,Z1779⟩,(R u126 (R u121 Z2998 121) 126),Z4958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5046 u63 63) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z6202,Z935,Z935⟩,⟨Z1894,Z6939,Z1894,Z1894⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z302 7),(R Z5480 u63 63),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1116,Z6382,Z1116,Z1116⟩,⟨(R u57 Z2102 57),Z7248,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3470⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5772 u48 48) u60 60) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1355,Z6592,Z1355,Z1355⟩,⟨(R u126 Z2391 126),Z7598,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3679⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6000,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6795,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u126 Z2806 126),(R Z4367 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5283 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6252,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7044,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3325⟩,⟨⟨Z387,(R (R Z5540 u60 60) u124 124),Z387,Z387⟩,⟨(R u7 Z1145 7),Z6430,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2166 108),Z7300,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3534⟩,⟨⟨Z551,(R Z5807 u115 115),Z551,Z551⟩,⟨Z1393,Z6652,Z1393,Z1393⟩,⟨Z2439,Z7690,Z2439,Z2439⟩,Z3737⟩,⟨⟨Z704,Z6052,Z704,Z704⟩,⟨(R u65 Z1692 65),Z6840,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4749 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5357 u100 100) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,Z6306,Z1030,Z1030⟩,⟨Z1966,Z7076,Z1966,Z1966⟩,Z3380⟩,⟨⟨Z441,(R (R Z5580 u63 63) u115 115),Z441,Z441⟩,⟨(R u121 Z1271 121),Z6492,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2225 108),Z7444,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3593⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5848 u48 48) u60 60) u124 124),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1475,Z6719,Z1475,Z1475⟩,⟨(R u57 Z2512 57),Z7769,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨(R u79 Z788 79),Z6100,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1734,Z6887,Z1734,Z1734⟩,(R u121 Z2953 121),(R (R Z4881 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5413 u60 60) u124 124),Z247,Z247⟩,⟨Z1077,Z6348,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z7176,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3433⟩,⟨⟨Z480,(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),Z480,Z480⟩,⟨Z1316,Z6538,Z1316,Z1316⟩,⟨(R (R Z2320 u46 46) u61 61),Z7525,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u79 Z626 79),Z5968,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u126 Z1545 126),Z6753,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2637 u52 52),Z3839⟩,⟨⟨(R u65 Z856 65),Z6166,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6909,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u57 Z3034 57),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5053 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z6210,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1905,Z6965,Z1905,Z1905⟩,Z3256⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5492 u48 48) u60 60) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,Z6400,Z1123,Z1123⟩,⟨(R u121 Z2119 121),Z7258,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨Z522,(R Z5779 u115 115),Z522,Z522⟩,⟨Z1368,Z6610,Z1368,Z1368⟩,⟨Z2401,Z7613,Z2401,Z2401⟩,Z3692⟩,⟨⟨Z686,Z6008,Z686,Z686⟩,⟨(R u32 Z1623 32),Z6808,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u126 Z2818 126),(R (R Z4545 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5301 u60 60) u114 114) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6264,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1951,Z7055,Z1951,Z1951⟩,Z3341⟩,⟨⟨(R u1 Z401 1),Z5551,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1182,Z6450,Z1182,Z1182⟩,⟨Z2187,Z7356,Z2187,Z2187⟩,Z3550⟩,⟨⟨Z558,(R (R (R Z5821 u48 48) u60 60) u124 124),Z558,Z558⟩,⟨(R u32 Z1400 32),Z6664,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2448 u103 103),Z7705,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3753⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6060,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1700 65),Z6848,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2920 120),(R (R Z4811 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z5371 u60 60) u124 124),Z159,Z159⟩,⟨Z1044,Z6316,Z1044,Z1044⟩,⟨Z1972,Z7122,Z1972,Z1972⟩,Z3386⟩,⟨⟨Z456,(R Z5655 u100 100),Z456,Z456⟩,⟨(R u121 Z1279 121),Z6502,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2275 108),Z7448,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3608⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5858 u60 60) u114 114) u124 124),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1481,Z6725,Z1481,Z1481⟩,⟨(R u57 Z2522 57),Z7777,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3803⟩,⟨⟨Z811,Z6114,Z811,Z811⟩,⟨(R Z1760 u100 100),Z6891,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2957 121),(R (R (R Z4896 u60 60) u115 115) u124 124)⟩⟩,⟨⟨⟨Z268,(R Z5425 u114 114),Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z6356,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2053 u56 56),Z7194,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3441⟩,⟨⟨Z484,(R (R Z5730 u60 60) u124 124),Z484,Z484⟩,⟨Z1322,Z6550,Z1322,Z1322⟩,⟨Z2342,Z7547,Z2342,Z2342⟩,Z3651⟩,⟨⟨Z635,Z5976,Z635,Z635⟩,⟨(R u32 Z1554 32),Z6757,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2741 u54 54) u61 61),Z3861⟩,⟨⟨Z873,Z6176,Z873,Z873⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z6918,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,(R (R Z3069 u115 115) u124 124),(R (R (R Z5000 u60 60) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5027 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),Z6188,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6925,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u126 Z3197 126)⟩,⟨⟨Z292,(R (R Z5453 u63 63) u100 100),Z292,Z292⟩,⟨Z1104,Z6366,Z1104,Z1104⟩,⟨Z2083,Z7206,Z2083,Z2083⟩,Z3449⟩,⟨⟨Z489,(R (R Z5748 u60 60) u124 124),Z489,Z489⟩,⟨Z1338,Z6570,Z1338,Z1338⟩,⟨(R u126 Z2377 126),Z7589,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3665⟩,⟨⟨Z653,Z5986,Z653,Z653⟩,⟨(R u79 Z1591 79),Z6782,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2761,(R (R Z4041 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5221 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z6224,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1922 u69 69),Z6994,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3317⟩,⟨⟨(R u7 Z338 7),(R (R Z5502 u63 63) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1128,Z6414,Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z7273,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517⟩,⟨⟨Z535,Z5792,Z535,Z535⟩,⟨Z1384,Z6630,Z1384,Z1384⟩,⟨(R (R Z2427 u15 15) u63 63),Z7652,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3712⟩,⟨⟨Z695,Z6026,Z695,Z695⟩,⟨Z1659,Z6819,Z1659,Z1659⟩,(R Z2851 u63 63),(R (R Z4643 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5319,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6276,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1957,Z7068,Z1957,Z1957⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R Z5565 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z6462,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2216 108),Z7404,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3569⟩,⟨⟨(R Z572 u44 44),(R (R (R Z5837 u60 60) u63 63) u124 124),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u84 Z1434 84),Z6688,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2491 108),Z7735,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3775⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6072,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1712,Z6860,Z1712,Z1712⟩,(R u57 Z2946 57),(R (R Z4842 u48 48) u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5395 u60 60) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1067,Z6326,Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z7132,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3417⟩,⟨⟨Z469,(R (R Z5686 u63 63) u100 100),Z469,Z469⟩,⟨Z1302,Z6514,Z1302,Z1302⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z7463,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,Z3615⟩,⟨⟨Z593,(R (R (R Z5871 u60 60) u63 63) u124 124),Z593,Z593⟩,⟨Z1497,Z6737,Z1497,Z1497⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7820,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),Z6132,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,(R u121 Z2963 121),Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5041 u48 48) u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z6196,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,Z6936,Z1879,Z1879⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5471 u60 60) u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1110,Z6374,Z1110,Z1110⟩,⟨(R u57 Z2097 57),Z7221,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3456⟩,⟨⟨Z493,(R (R Z5766 u60 60) u124 124),Z493,Z493⟩,⟨Z1346,Z6580,Z1346,Z1346⟩,⟨(R u126 Z2386 126),Z7594,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3674⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5994,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6786,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2770,(R (R Z4247 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5266 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),Z6240,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,Z7038,Z1928,Z1928⟩,Z3321⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5530 u60 60) u100 100) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z6422,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7297,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3527⟩,⟨⟨Z547,(R (R (R Z5800 u48 48) u60 60) u124 124),Z547,Z547⟩,⟨Z1390,Z6642,Z1390,Z1390⟩,⟨Z2433,Z7661,Z2433,Z2433⟩,Z3718⟩,⟨⟨Z701,Z6044,Z701,Z701⟩,⟨(R u1 Z1677 1),Z6832,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u120 Z2907 120),(R (R (R Z4729 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5353 u100 100),Z87,Z87⟩,⟨Z1023,Z6296,Z1023,Z1023⟩,⟨Z1962,Z7073,Z1962,Z1962⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5575 u60 60) u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6472,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2222 108),Z7434,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3575⟩,⟨⟨Z577,(R (R Z5843 u48 48) u115 115),Z577,Z577⟩,⟨(R (R Z1469 u30 30) u61 61),Z6715,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2504 u128 128),Z7743,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3782⟩,⟨⟨(R u32 Z770 32),Z6082,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1724,Z6884,Z1724,Z1724⟩,(R u121 Z2950 121),Z4860⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5406 u60 60) u114 114) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u69 69),Z6338,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1992 7),Z7152,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427⟩,⟨⟨Z477,(R (R (R Z5697 u63 63) u100 100) u114 114),Z477,Z477⟩,⟨(R (R Z1313 u30 30) u58 58),Z6532,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7492,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3635⟩,⟨⟨(R Z621 u15 15),Z5962,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1535 126),Z6742,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2632,Z3833⟩,⟨⟨(R u65 Z851 65),Z6142,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6905,Z1787,Z1787⟩,Z3018,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5047 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z6204,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z6940,Z1897,Z1897⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z303 7),(R (R Z5486 u60 60) u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1118,Z6390,Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z7251,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3471⟩,⟨⟨Z517,(R (R Z5773 u48 48) u63 63),Z517,Z517⟩,⟨Z1358,Z6600,Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z7599,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨Z680,Z6002,Z680,Z680⟩,⟨(R u32 Z1614 32),Z6798,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u126 Z2807 126),(R (R Z4415 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5288,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6256,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7046,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3326⟩,⟨⟨(R u1 Z389 1),(R Z5544 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z6432,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2173 108),Z7301,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3545⟩,⟨⟨Z552,(R (R (R Z5809 u60 60) u115 115) u124 124),Z552,Z552⟩,⟨Z1394,Z6654,Z1394,Z1394⟩,⟨(R u79 Z2440 79),Z7692,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3738⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6054,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1694 65),Z6841,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2914 120),(R (R Z4782 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5358 u100 100) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z6308,Z1032,Z1032⟩,⟨Z1968,Z7097,Z1968,Z1968⟩,Z3382⟩,⟨⟨Z450,(R (R Z5582 u60 60) u124 124),Z450,Z450⟩,⟨(R u121 Z1274 121),Z6494,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,Z7445,Z2241,Z2241⟩,Z3594⟩,⟨⟨Z583,(R (R Z5849 u48 48) u63 63),Z583,Z583⟩,⟨Z1476,Z6720,Z1476,Z1476⟩,⟨(R u57 Z2515 57),Z7770,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3789⟩,⟨⟨(R u79 Z791 79),Z6104,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1743,Z6888,Z1743,Z1743⟩,(R u121 Z2954 121),(R (R (R Z4887 u48 48) u60 60) u124 124)⟩⟩,⟨⟨⟨Z262,(R Z5414 u63 63),Z262,Z262⟩,⟨Z1079,Z6350,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z7191,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3434⟩,⟨⟨Z481,(R Z5710 u48 48),Z481,Z481⟩,⟨Z1317,Z6542,Z1317,Z1317⟩,⟨Z2330,Z7531,Z2330,Z2330⟩,Z3645⟩,⟨⟨(R u79 Z628 79),Z5970,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u126 Z1546 126),Z6754,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2719,Z3840⟩,⟨⟨Z859,Z6168,Z859,Z859⟩,⟨(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),Z6910,(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115)⟩,(R u121 Z3056 121),(R Z4972 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5056 u60 60) u63 63) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z6212,Z943,Z943⟩,⟨Z1914,Z6975,Z1914,Z1914⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5493 u48 48) u63 63),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1124,Z6404,Z1124,Z1124⟩,⟨(R u121 Z2121 121),Z7259,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3500⟩,⟨⟨(R u79 Z525 79),(R (R (R Z5781 u60 60) u115 115) u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1370,Z6618,Z1370,Z1370⟩,⟨Z2412,Z7636,Z2412,Z2412⟩,Z3696⟩,⟨⟨Z689,Z6010,Z689,Z689⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6810,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,Z2825,(R (R Z4547 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5305 u60 60) u115 115) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),Z6266,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1952,Z7058,Z1952,Z1952⟩,Z3351⟩,⟨⟨(R u1 Z402 1),(R (R Z5557 u60 60) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1196 32),Z6452,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,Z7357,Z2189,Z2189⟩,Z3563⟩,⟨⟨Z560,(R (R (R Z5826 u60 60) u114 114) u124 124),Z560,Z560⟩,⟨(R u32 Z1406 32),Z6670,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u108 Z2481 108),Z7707,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3754⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6062,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1701 65),Z6849,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4812 u63 63)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5374,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,Z6318,Z1046,Z1046⟩,⟨Z1973,Z7127,Z1973,Z1973⟩,Z3388⟩,⟨⟨Z459,(R (R (R Z5661 u60 60) u100 100) u124 124),Z459,Z459⟩,⟨(R u121 Z1280 121),Z6506,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2281 108),Z7453,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3610⟩,⟨⟨Z589,(R (R Z5859 u63 63) u114 114),Z589,Z589⟩,⟨Z1484,Z6726,Z1484,Z1484⟩,⟨(R u121 Z2550 121),Z7800,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),Z6116,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6892,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2959 121),(R (R Z4899 u60 60) u124 124)⟩⟩,⟨⟨⟨Z269,Z5427,Z269,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),Z6358,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7202,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3443⟩,⟨⟨Z485,(R (R Z5732 u48 48) u114 114),Z485,Z485⟩,⟨Z1326,Z6558,Z1326,Z1326⟩,⟨Z2344,Z7568,Z2344,Z2344⟩,Z3653⟩,⟨⟨(R u79 Z637 79),Z5978,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1555 32),Z6759,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R Z2743 u54 54) u61 61),Z3866⟩,⟨⟨Z882,Z6178,Z882,Z882⟩,⟨Z1819,Z6919,Z1819,Z1819⟩,(R u126 (R u121 Z3151 121) 126),Z5008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5034 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z6190,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6926,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u126 Z3198 126)⟩,⟨⟨Z293,Z5454,Z293,Z293⟩,⟨Z1105,Z6368,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z7207,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3451⟩,⟨⟨Z490,(R Z5749 u63 63),Z490,Z490⟩,⟨Z1339,Z6572,Z1339,Z1339⟩,⟨(R u126 Z2380 126),Z7590,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3666⟩,⟨⟨Z654,Z5988,Z654,Z654⟩,⟨Z1592,Z6783,Z1592,Z1592⟩,Z2766,(R (R Z4043 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5227,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z6230,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6995,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3318⟩,⟨⟨(R u7 Z339 7),(R (R Z5504 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z6416,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z7278,Z2136,Z2136⟩,Z3519⟩,⟨⟨(R u79 Z538 79),(R (R Z5794 u60 60) u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1385,Z6632,Z1385,Z1385⟩,⟨Z2428,Z7654,Z2428,Z2428⟩,Z3713⟩,⟨⟨Z696,Z6028,Z696,Z696⟩,⟨(R u1 Z1663 1),Z6822,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2853 120),(R (R (R Z4667 u48 48) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5325 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6284,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1959,Z7069,Z1959,Z1959⟩,Z3359⟩,⟨⟨(R u65 Z427 65),(R Z5568 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z6464,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2217 108),Z7413,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3570⟩,⟨⟨Z573,(R (R Z5839 u48 48) u114 114),Z573,Z573⟩,⟨(R (R Z1443 u96 96) u124 124),Z6706,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u108 Z2493 108),Z7736,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3776⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6074,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1714,Z6866,Z1714,Z1714⟩,(R u57 Z2947 57),(R (R (R Z4847 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5399 u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6328,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),Z7134,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3422⟩,⟨⟨Z470,(R (R (R (R Z5691 u48 48) u60 60) u100 100) u124 124),Z470,Z470⟩,⟨(R (R Z1310 u30 30) u58 58),Z6522,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),Z7469,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,Z3619⟩,⟨⟨Z599,Z5954,Z599,Z599⟩,⟨Z1498,Z6738,Z1498,Z1498⟩,⟨(R (R Z2585 u54 54) u58 58),Z7824,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u65 Z845 65),Z6134,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z6898,Z1771,Z1771⟩,(R u121 Z2964 121),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5043 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u114 114),Z6198,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1885,Z6937,Z1885,Z1885⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5472 u63 63),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1113,Z6376,Z1113,Z1113⟩,⟨(R u57 Z2099 57),Z7227,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3458⟩,⟨⟨Z503,(R (R Z5768 u48 48) u114 114),Z503,Z503⟩,⟨Z1347,Z6582,Z1347,Z1347⟩,⟨(R u126 Z2388 126),Z7596,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3675⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5996,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),Z6788,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2771,(R (R Z4305 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5273,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6244,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1931,Z7042,Z1931,Z1931⟩,Z3322⟩,⟨⟨(R u7 Z343 7),(R (R Z5531 u63 63) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z6424,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7298,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3530⟩,⟨⟨Z548,(R (R Z5801 u48 48) u63 63),Z548,Z548⟩,⟨Z1391,Z6644,Z1391,Z1391⟩,⟨(R u79 Z2434 79),Z7662,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3722⟩,⟨⟨Z702,Z6046,Z702,Z702⟩,⟨(R u1 Z1678 1),Z6834,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u120 Z2908 120),(R (R (R Z4731 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5354 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z6300,Z1025,Z1025⟩,⟨Z1963,Z7074,Z1963,Z1963⟩,Z3376⟩,⟨⟨Z436,(R (R Z5576 u63 63) u114 114),Z436,Z436⟩,⟨(R u121 Z1268 121),Z6476,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2223 108),Z7436,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3589⟩,⟨⟨(R u108 Z579 108),(R (R (R (R Z5845 u48 48) u60 60) u115 115) u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6716,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z7749,Z2507,Z2507⟩,Z3783⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z6090,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1726,Z6885,Z1726,Z1726⟩,(R u121 Z2951 121),(R (R Z4866 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5408 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6340,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3428⟩,⟨⟨Z478,(R (R (R (R Z5700 u60 60) u100 100) u115 115) u124 124),Z478,Z478⟩,⟨(R (R Z1314 u30 30) u58 58),Z6534,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7505,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3641⟩,⟨⟨(R Z623 u15 15),Z5964,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 Z1536 126),Z6743,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2634 u52 52),Z3835⟩,⟨⟨(R u65 Z853 65),Z6150,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6906,Z1788,Z1788⟩,(R u57 Z3032 57),(R (R Z4964 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5049 u60 60) u115 115) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z6206,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,Z6941,Z1902,Z1902⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u7 Z305 7),(R Z5487 u63 63),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,Z6392,Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z7252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3472⟩,⟨⟨(R Z518 u15 15),(R Z5775 u114 114),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1361,Z6602,Z1361,Z1361⟩,⟨(R u126 Z2394 126),Z7605,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3690⟩,⟨⟨Z683,Z6004,Z683,Z683⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6799,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u126 (R u120 Z2812 120) 126),(R (R (R Z4505 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5290 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),Z6260,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7048,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3328⟩,⟨⟨(R u1 Z392 1),(R (R Z5549 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z6440,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2175 108),Z7322,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3546⟩,⟨⟨Z554,(R (R Z5812 u60 60) u124 124),Z554,Z554⟩,⟨(R u32 Z1395 32),Z6656,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u79 Z2443 79),Z7697,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3739⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6056,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1695 65),Z6843,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2916 116) 120),Z4791⟩⟩,⟨⟨⟨Z141,(R (R (R Z5361 u60 60) u100 100) u124 124),Z141,Z141⟩,⟨Z1038,Z6310,Z1038,Z1038⟩,⟨Z1969,Z7101,Z1969,Z1969⟩,Z3384⟩,⟨⟨Z452,(R Z5583 u63 63),Z452,Z452⟩,⟨(R u121 Z1276 121),Z6496,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2269 108),Z7446,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3595⟩,⟨⟨(R u108 Z585 108),(R (R (R (R Z5852 u48 48) u60 60) u63 63) u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1478,Z6721,Z1478,Z1478⟩,⟨(R u57 Z2516 57),Z7771,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3791⟩,⟨⟨Z797,Z6110,Z797,Z797⟩,⟨Z1756,Z6889,Z1756,Z1756⟩,(R u121 Z2955 121),(R (R Z4888 u48 48) u63 63)⟩⟩,⟨⟨⟨Z265,(R (R (R Z5417 u60 60) u63 63) u124 124),Z265,Z265⟩,⟨Z1082,Z6352,Z1082,Z1082⟩,⟨Z2030,Z7192,Z2030,Z2030⟩,Z3437⟩,⟨⟨Z482,(R (R Z5715 u60 60) u124 124),Z482,Z482⟩,⟨Z1319,Z6544,Z1319,Z1319⟩,⟨Z2332,Z7539,Z2332,Z2332⟩,Z3647⟩,⟨⟨(R u79 Z629 79),Z5972,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z1547 u96 96),Z6755,(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2735,Z3841⟩,⟨⟨Z864,Z6172,Z864,Z864⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z6911,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,(R u121 Z3057 121),(R (R Z4977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5204,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),Z6214,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6982,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5497 u60 60) u114 114) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,Z6408,Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z7265,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3501⟩,⟨⟨(R u79 Z526 79),(R (R Z5784 u60 60) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1372,Z6620,Z1372,Z1372⟩,⟨(R (R Z2423 u15 15) u48 48),Z7645,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3707⟩,⟨⟨Z690,Z6012,Z690,Z690⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6811,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,Z2837,(R (R Z4583 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5308 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6268,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1953,Z7059,Z1953,Z1953⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R Z5558 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6454,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2207,Z7362,Z2207,Z2207⟩,Z3564⟩,⟨⟨Z563,(R (R (R Z5830 u60 60) u115 115) u124 124),Z563,Z563⟩,⟨(R u84 Z1422 84),Z6672,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2482,Z7713,Z2482,Z2482⟩,Z3756⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6064,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1703 65),Z6851,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4824 u60 60) u124 124)⟩⟩,⟨⟨⟨Z163,(R Z5375 u48 48),Z163,Z163⟩,⟨Z1049,Z6320,Z1049,Z1049⟩,⟨Z1974,Z7128,Z1974,Z1974⟩,Z3390⟩,⟨⟨Z460,(R (R (R Z5670 u60 60) u100 100) u124 124),Z460,Z460⟩,⟨Z1282,Z6508,Z1282,Z1282⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z7454,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3611⟩,⟨⟨(R u108 Z590 108),(R (R (R (R Z5862 u60 60) u63 63) u114 114) u124 124),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1487,Z6731,Z1487,Z1487⟩,⟨(R u121 Z2551 121),Z7802,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),Z6120,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6893,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z2960 121),(R (R (R Z4903 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z5429 u60 60) u124 124),Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z6360,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7203,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3445⟩,⟨⟨Z486,(R (R (R Z5736 u48 48) u60 60) u124 124),Z486,Z486⟩,⟨Z1331,Z6560,Z1331,Z1331⟩,⟨Z2345,Z7572,Z2345,Z2345⟩,Z3658⟩,⟨⟨(R u79 Z641 79),Z5980,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1558 32),Z6764,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R (R Z2744 u54 54) u61 61),Z3868⟩,⟨⟨Z883,Z6180,Z883,Z883⟩,⟨Z1822,Z6922,Z1822,Z1822⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5010 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32316 ok32316)
