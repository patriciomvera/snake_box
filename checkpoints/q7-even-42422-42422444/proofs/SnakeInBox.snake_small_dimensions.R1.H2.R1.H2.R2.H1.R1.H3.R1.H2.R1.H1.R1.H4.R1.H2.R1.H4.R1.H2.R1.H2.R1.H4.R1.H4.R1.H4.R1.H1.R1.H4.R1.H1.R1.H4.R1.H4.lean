import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s13333 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7453313345080875483148) (lf 155653) (lf 155653)) (lf 98531217821735768159698950) (lf 1117028512710705334) (lf 981884780768084022)) (node (node (lf 1812127763) (lf 7674755362948341383224) (lf 1812127763) (lf 1812127763)) (lf 7449862223) (lf 3244337) (lf 1080980467258097748)) (node (lf 1515657) (lf 66526426865689) (lf 3187075) (lf 1130504671472320532)) (node (lf 1107986675685277862) (lf 16175177963) (lf 1116994970222805020) (lf 1130534360702631992))) (node (node (node (lf 2483101701) (lf 891794095985967124) (lf 2483101701) (lf 2483101701)) (lf 48933703852041) (lf 8523735135) (lf 8634058113476532584506)) (node (node (lf 10256632912558071889926) (lf 1071965570348023878) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 5839167571) (lf 3178821) (lf 1026940568519573594)) (node (lf 1351104630041640972) (lf 53332690034775) (lf 954862082686615576) (lf 138000520839194)) (node (lf 1531963) (lf 16040935654) (lf 8633913990591875072044) (lf 138002265997386))) (node (node (node (lf 73735) (lf 891802892078989348) (lf 73735) (lf 73735)) (lf 129207314784459) (lf 3260681) (lf 8043744296414825070664)) (node (lf 156132597514260) (lf 1098999269653364932) (lf 3244369) (lf 1117024657037197408)) (node (lf 7449468967) (lf 195719848296484) (lf 109959619084312) (lf 1130496976098770982)) (node (lf 12617973936) (lf 2023669) (lf 8855392017465150701620) (lf 74772696449032))) (node (node (node (lf 80999653353768227677749252) (lf 828755795830571050) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 121510062301381) (lf 3211543) (lf 9150539935839179931724)) (node (lf 10847144912193109417990) (lf 135254360342726) (lf 3391845) (lf 137998104707084)) (node (lf 12282388627) (lf 1892553) (lf 119855223881752) (lf 138000118562858)) (node (lf 117111478853827) (lf 2007221) (lf 1053941277307781172) (lf 74773099642888)))) (node (node (node (node (lf 286739) (lf 828743699054903316) (lf 286739) (lf 286739)) (lf 126458200129735) (lf 2056427) (lf 1080963973644025910)) (node (node (lf 29139004497941) (lf 1071957873766629432) (lf 29139004497941) (lf 29139004497941)) (lf 44535388905489) (lf 3424565) (lf 8855419057754612645974)) (node (lf 90068884532267569981440010) (lf 66526426767385) (lf 98959536390168) (lf 138000118136854)) (node (lf 135252212596902) (lf 16175177901) (lf 1117009263874179100) (lf 16845045822))) (node (node (node (lf 4630618117) (lf 91265370996758) (lf 4630618117) (lf 4630618117)) (lf 13490512069) (lf 1040497) (lf 102263037886522)) (node (lf 13745439023113) (lf 14698586323) (lf 3211591) (lf 1026940570264436826)) (node (lf 97318390243469) (lf 69825364418639) (lf 98964502642712) (lf 138002668584986)) (node (lf 137451571470514) (lf 16175194321) (lf 94566456492076) (lf 138002668699728))) (node (node (node (lf 1122313) (lf 828753595062485030) (lf 1122313) (lf 1122313)) (lf 128657491845314) (lf 3195149) (lf 963880279876485192)) (node (lf 2886000675) (lf 1098999269653250196) (lf 3473749) (lf 1080989263351119972)) (node (lf 11216124826914795126800) (lf 61029808136231) (lf 116554675683352) (lf 137999849865254)) (node (lf 5033746499) (lf 2023651) (lf 963869282746941492) (lf 747672310840082440))) (node (node (node (lf 13691363460) (lf 828759094365454384) (lf 13691363460) (lf 13691363460)) (lf 121509793800333) (lf 3326231) (lf 9150666036628746534988)) (node (lf 11879637157) (lf 48934106603545) (lf 3539301) (lf 1130496974353940492)) (node (lf 1387139475112869924) (lf 2040049) (lf 1080989262411497496) (lf 1130512369932877872)) (node (lf 125908377247941) (lf 8121147479) (lf 8043618185729653817398) (lf 6051198665889813790732)))) (node (node (node (node (lf 1335429) (lf 6493992585651732906004) (lf 1335429) (lf 1335429)) (lf 48933166964805) (lf 2056381) (lf 9150611981338590085174)) (node (node (lf 83417800140907063963435012) (lf 6308954174) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101553901283135817486237712) (lf 3277113) (lf 1080981565830070358)) (node (lf 1053944578930204834) (lf 52232909840411) (lf 125351036682264) (lf 138001997414422)) (node (lf 66524279136281) (lf 69826572574823) (lf 8456503324) (lf 134703328460868))) (node (node (node (lf 11074084997) (lf 108857557303318) (lf 11074084997) (lf 11074084997)) (lf 13490512009) (lf 925793) (lf 1053944575842664506)) (node (lf 48929945346057) (lf 1744981) (lf 3342663) (lf 1080989262411497568)) (node (lf 3288719403) (lf 7181492323) (lf 1053944574500093976) (lf 1130496975964553252)) (node (lf 1548461) (lf 16174948529) (lf 8412535051706494795828) (lf 138004682096728))) (node (node (node (lf 9740205143286557491204) (lf 7674674288259443916838) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 42336231399437) (lf 3162383) (lf 1117002666804510792)) (node (lf 55528894275619) (lf 48934106488855) (lf 3178841) (lf 1117021358905032810)) (node (lf 16174686381) (lf 16040911047) (lf 1117009263874179096) (lf 1130534359494672422)) (node (lf 14161633475) (lf 2056371) (lf 981883681256456244) (lf 882780298319216648))) (node (node (node (lf 1140957193) (lf 96763332198448) (lf 1140957193) (lf 1140957193)) (lf 5436465223) (lf 3227943) (lf 9150548947436481200212)) (node (lf 1515687) (lf 66526426882121) (lf 3162479) (lf 1130512367516958732)) (node (lf 9002857885867424759972) (lf 61030076604459) (lf 126452293746712) (lf 1130534360165761072)) (node (lf 8412670170696942895236) (lf 8523800631) (lf 900819987475267638) (lf 6789068428839538032652)))) (node (node (node (node (lf 1597603) (lf 7305739396888977145876) (lf 1597603) (lf 1597603)) (lf 48933166964745) (lf 1941725) (lf 1080963974583681078)) (node (node (lf 116558232961156) (lf 1071964470836396100) (lf 116558232961156) (lf 116558232961156)) (lf 14027423944) (lf 3244351) (lf 1026938371241181270)) (node (lf 26941055131661) (lf 137453719216338) (lf 8455946264) (lf 138004682096662)) (node (lf 16711622839) (lf 69826438291503) (lf 9150395803058917769260) (lf 134703462727750))) (node (node (node (lf 13221601413) (lf 6789167521225479897124) (lf 13221601413) (lf 13221601413)) (lf 14027399305) (lf 3318163) (lf 7896161336625625464904)) (node (lf 48932092846101) (lf 1531272257522516036) (lf 3195211) (lf 1117019159478976608)) (node (lf 3154468903) (lf 195719848542276) (lf 963880277192015896) (lf 137999715647524)) (node (lf 1432213954964668462) (lf 811091) (lf 819754096684089396) (lf 6789068426640514777096))) (node (node (node (lf 352267) (lf 7305793449980110340134) (lf 352267) (lf 352267)) (lf 114912724082885) (lf 3178773) (lf 1026930674659786824)) (node (lf 8412526040113556504708) (lf 14430126278) (lf 3440987) (lf 1130493675550572552)) (node (lf 3557187619) (lf 16711999717) (lf 1035945568885194776) (lf 1130512369530224682)) (node (lf 55531042054213) (lf 9224480056518695862450) (lf 1116991671688233012) (lf 8781532959386884407304))) (node (node (node (lf 5435957257) (lf 7674728341350577111096) (lf 5435957257) (lf 5435957257)) (lf 6375989323) (lf 3195179) (lf 116556689047636)) (node (lf 1515685) (lf 66526963769429) (lf 3539315) (lf 1130534357749841932)) (node (lf 34638441930775) (lf 9224444023324234498218) (lf 1080962874132037660) (lf 1103496270263746616)) (node (lf 56630687899719) (lf 16712130743) (lf 954863185017077814) (lf 666609716973174796))))) (node (node (node (node (node (lf 286725) (lf 7674674273965792755724) (lf 286725) (lf 286725)) (lf 117661167575234) (lf 2039929) (lf 8634058111277509328950)) (node (node (lf 12013707411) (lf 909828285704781880) (lf 12013707411) (lf 12013707411)) (lf 1712209) (lf 3309873) (lf 1117009264277127252)) (node (lf 828759099600830600) (lf 66526963769417) (lf 3219847) (lf 137998642118676)) (node (lf 135252279746738) (lf 15906726093) (lf 109959619084316) (lf 138001997414462))) (node (node (node (lf 4630585349) (lf 936830092259754004) (lf 4630585349) (lf 4630585349)) (lf 12101460473106039095364) (lf 8523735103) (lf 981886981804605498)) (node (node (lf 10256777027746147745798) (lf 114355518242896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 6107603027) (lf 3195205) (lf 1080983764853325914)) (node (lf 1351106279510409228) (lf 69825498701915) (lf 1026919677798285336) (lf 138001057775642)) (node (lf 34638576050203) (lf 1974385) (lf 9150422824656682041388) (lf 138002266046538))) (node (node (node (lf 188423) (lf 90166262431780) (lf 188423) (lf 188423)) (lf 119860459299010) (lf 3293449) (lf 963880277863219272)) (node (lf 1335331) (lf 1098999269653364884) (lf 3342673) (lf 131949851967584)) (node (lf 7449600047) (lf 15369543845) (lf 112156629106712) (lf 1130500274633703462)) (node (lf 1597507) (lf 2056437) (lf 9150539922645040398388) (lf 6789149491433807593480))) (node (node (node (lf 81000833945388945089052676) (lf 7305793452179133595690) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 130306155323589) (lf 3227927) (lf 1117004865827766348)) (node (lf 12282290339) (lf 53332287348821) (lf 3424613) (lf 137998104739852)) (node (lf 6863008549520194945170) (lf 1974501) (lf 131948912312344) (lf 1130534359763107882)) (node (lf 117111747289283) (lf 2023543) (lf 1080962875072053300) (lf 1071931485487562760)))) (node (node (node (node (lf 548883) (lf 81369766215700) (lf 548883) (lf 548883)) (lf 126458200121538) (lf 2056411) (lf 1116992771199860790)) (node (node (lf 46731190542357) (lf 891820483057057854) (lf 46731190542357) (lf 46731190542357)) (lf 62128917192781) (lf 3473717) (lf 9150566962934502342742)) (node (lf 129205167038635) (lf 103971162662587912732344344) (lf 100059182235672) (lf 138000520839190)) (node (lf 1515577) (lf 15906676941) (lf 1080981565829988380) (lf 16845094974))) (node (node (node (lf 4630683653) (lf 101160975794198) (lf 4630683653) (lf 4630683653)) (lf 110514274869385) (lf 1040481) (lf 9150611983537613340730)) (node (lf 31337759301653) (lf 14295916739) (lf 3227975) (lf 1053962168028708954)) (node (lf 130304007577741) (lf 53332690018385) (lf 837769590141796376) (lf 16845094938)) (node (lf 137451571470506) (lf 16175194289) (lf 9150611975841031946284) (lf 1130534362313244752))) (node (node (node (lf 9739988966106397196292) (lf 7231952430489609371686) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1679437) (lf 3244301) (lf 981894676372734024)) (node (lf 11476967587) (lf 1761367) (lf 3490133) (lf 1117018060370149476)) (node (lf 1369155862660497424) (lf 13208400242012121219142) (lf 1026937269984591896) (lf 1130512369261789222)) (node (lf 13356277955) (lf 2023635) (lf 8855401024664405458996) (lf 7231952413996934955016))) (node (node (node (lf 13691617421) (lf 7305793455477668479024) (lf 13691617421) (lf 13691617421)) (lf 8707854107422429315212) (lf 3440925) (lf 1117004866230616140)) (node (lf 12416508069) (lf 53332287348809) (lf 3359079) (lf 1130500272888872972)) (node (lf 1387139475112869908) (lf 1974473) (lf 1117018059967332376) (lf 1130514568956166192)) (node (lf 117111747289221) (lf 8121147447) (lf 8633913996089433210934) (lf 6124985642184786214924)))) (node (node (node (node (lf 1597573) (lf 6789149498030877360148) (lf 1597573) (lf 1597573)) (lf 40136939708425) (lf 2007277) (lf 1026920779055136822)) (node (node (lf 83418980732527781374738436) (lf 891820484667686980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101553901350691461298487312) (lf 3359035) (lf 1117010363385905238)) (node (lf 128655344099490) (lf 1558297154224275482) (lf 126450682527768) (lf 138002265882646)) (node (lf 66524279119897) (lf 62129856897071) (lf 125352782102556) (lf 134703328510020))) (node (node (node (lf 13221568645) (lf 828753594659684378) (lf 13221568645) (lf 13221568645)) (lf 14027399365) (lf 3187075) (lf 1116994970625966138)) (node (lf 48932092846103) (lf 48933972369477) (lf 3457353) (lf 1117018059967332448)) (node (lf 3288719399) (lf 15772442819) (lf 102263037575192) (lf 1130500274499485732)) (node (lf 69823216705591) (lf 1085498367919390896) (lf 8633895980591412068404) (lf 138004682096734))) (node (node (node (lf 13422895236) (lf 828753596807315494) (lf 13422895236) (lf 13422895236)) (lf 44535388872717) (lf 3244303) (lf 109959619280968)) (node (lf 55528894341157) (lf 52232641372183) (lf 3227993) (lf 1117024657439916144)) (node (lf 1974449) (lf 16040911015) (lf 116556688949272) (lf 1130500274902138922)) (node (lf 1613893) (lf 1859795) (lf 981883683269722164) (lf 891787497708175368))) (node (node (node (lf 3288473613) (lf 101160975843384) (lf 3288473613) (lf 3288473613)) (lf 6376005711) (lf 3260711) (lf 963886876946251860)) (node (lf 1368201) (lf 48934106505241) (lf 3285391) (lf 134699570364428)) (node (lf 9002857885867424759956) (lf 1630363545429098538) (lf 136347898544152) (lf 138001057824824)) (node (lf 8412670172895966150788) (lf 7986798679) (lf 900819989488533558) (lf 666609714825691148)))) (node (node (node (node (lf 106663500726404) (lf 828743701202665492) (lf 106663500726404) (lf 106663500726404)) (lf 48933703852101) (lf 1941693) (lf 1116992771602710582)) (node (node (lf 116560313360530) (lf 936857580050448454) (lf 116560313360530) (lf 116560313360530)) (lf 131955422757064) (lf 3277119) (lf 9150621006130030886998)) (node (lf 24741897609229) (lf 14832853205) (lf 1080958476085461016) (lf 137999715434522)) (node (lf 1515701) (lf 110621361578709332567638062) (lf 8633895976193365557292) (lf 138001997611078))) (node (node (node (lf 11074183301) (lf 828752497295687716) (lf 11074183301) (lf 11074183301)) (lf 1663051) (lf 3178761) (lf 954873078608461896)) (node (lf 48932092846089) (lf 1531272257522515988) (lf 3490125) (lf 126452293746784)) (node (lf 4228243499) (lf 195719848542244) (lf 109957605818392) (lf 134701181026340)) (node (lf 1548473) (lf 811059) (lf 9150422829054728552500) (lf 666607517547266056))) (node (node (node (lf 614411) (lf 882796792335859750) (lf 614411) (lf 614411)) (lf 114912724082829) (lf 3195157) (lf 9150666034429723279432)) (node (lf 1368103) (lf 16510542034) (lf 3318163) (lf 1103483072902791176)) (node (lf 3959873587) (lf 1892581) (lf 1117010363385823256) (lf 1130514568553513002)) (node (lf 55531042086981) (lf 2040053) (lf 98964503003188) (lf 891787499318853640))) (node (node (node (lf 5436219409) (lf 882806687940509752) (lf 5436219409) (lf 5436219409)) (lf 7449731147) (lf 3309867) (lf 9150611997831264501844)) (node (lf 1351817) (lf 53332287332377) (lf 3252619) (lf 137998641610772)) (node (lf 31339772698647) (lf 9224444023324234301610) (lf 1116991671687872540) (lf 134702523154488)) (node (lf 98530627489893313900199942) (lf 16577781975) (lf 8855401025763917086774) (lf 6789149493632830849036))))) (node (node (node (node (node (lf 548869) (lf 828739303156154380) (lf 548869) (lf 548869)) (lf 126457260597442) (lf 1693419988264353848) (lf 981884782781349942)) (node (node (lf 14161191059) (lf 936849883469054008) (lf 14161191059) (lf 14161191059)) (lf 53331750395977) (lf 3375413) (lf 8412697199984778100822)) (node (lf 58827831877675) (lf 53332287234073) (lf 3416479) (lf 16844537878)) (node (lf 1107986675685277862) (lf 15906726061) (lf 1026937269984591900) (lf 138002265882686))) (node (node (node (lf 1409392645) (lf 81370169409556) (lf 1409392645) (lf 1409392645)) (lf 12101460473106039095304) (lf 69826438225983) (lf 1080966172667281466)) (node (node (lf 10256777044238889312262) (lf 130849266450520) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 6107619411) (lf 3342661) (lf 1117012562409160794)) (node (lf 97318390292645) (lf 69825498701911) (lf 1080962874132037656) (lf 16844832794)) (node (lf 1414164371814629418) (lf 7584211025) (lf 9150503889449974857772) (lf 1130534361910591562))) (node (node (node (lf 319495) (lf 6789167522324991524902) (lf 319495) (lf 319495)) (lf 128656552321218) (lf 3326217) (lf 8855401035659521736776)) (node (lf 2617548835) (lf 1098995421161226388) (lf 3375445) (lf 136347898544224)) (node (lf 1369121227842879504) (lf 9003074083391570215076) (lf 1080976068271767576) (lf 1103483074916057126)) (node (lf 4765294659) (lf 2007251) (lf 954862085505450036) (lf 7231871349203642138632))) (node (node (node (lf 81000834017446539126980612) (lf 891806190613872682) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 114912724033677) (lf 3277079) (lf 112158642536524)) (node (lf 15503646887) (lf 48934106603593) (lf 3457381) (lf 1130493675819008012)) (node (lf 1482805) (lf 2040037) (lf 136347495694360) (lf 1103483075587145776)) (node (lf 125908377182403) (lf 8523817079) (lf 1116991672091082804) (lf 666609712141336588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 81369766248468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1646665) (lf 2056379) (lf 100064014630966)) (node (node (lf 46732801155093) (lf 107758045659198) (lf 46732801155093) (lf 46732801155093)) (lf 62128917192777) (lf 3506485) (lf 981902374967394390)) (node (lf 102266125508770) (lf 103972048106303450790821912) (lf 109955994845208) (lf 16844832790)) (node (lf 31339772813337) (lf 15906480301) (lf 117656200593436) (lf 138004682096702))) (node (node (node (lf 9463472261) (lf 101161378447382) (lf 9463472261) (lf 9463472261)) (lf 14027399367) (lf 991345) (lf 9150620990736868098106)) (node (lf 48929945346069) (lf 14295916691) (lf 3260743) (lf 1080983765792981082)) (node (lf 8707709976289488486564) (lf 6913040483) (lf 1026920777309929496) (lf 138004682096666)) (node (lf 1548475) (lf 132507191877809) (lf 1053936879261270060) (lf 16442441816))) (node (node (node (lf 79791760533807327459983364) (lf 7305739406784581795878) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 44535388921925) (lf 3293453) (lf 981894678385999944)) (node (lf 11476983971) (lf 52232775721031) (lf 3539285) (lf 1080990362862747750)) (node (lf 1450157) (lf 13208400242012121219110) (lf 1035944469373550616) (lf 1130514568285077542)) (node (lf 13624713411) (lf 2023603) (lf 9150548929844295155764) (lf 7305739390291907379208))) (node (node (node (lf 385041) (lf 882802289893998640) (lf 385041) (lf 385041)) (lf 8707854109071898083468) (lf 3162407) (lf 963886874932985940)) (node (lf 1368229) (lf 66526963769431) (lf 3408231) (lf 1103483073171226636)) (node (lf 1387137825643986964) (lf 2040009) (lf 125352782102552) (lf 134701986332720)) (node (lf 8412670172896167502018) (lf 8523800679) (lf 9150422830154240180278) (lf 6272559594774731063308)))) (node (node (node (node (lf 1335443) (lf 6494019607249497178132) (lf 1335443) (lf 1335443)) (lf 48933703852103) (lf 2007261) (lf 8855473083357955145782)) (node (node (lf 83418980840614172431630340) (lf 8781541999571487998020) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 101553901350691461298454544) (lf 3473723) (lf 117656200675414)) (node (lf 1417261) (lf 1558295504352788506) (lf 131948911755288) (lf 138002668584982)) (node (lf 1405189058262908952) (lf 69826438324327) (lf 1117021358502264860) (lf 1130517868967493702))) (node (node (node (lf 10000375941) (lf 6308954138) (lf 10000375941) (lf 10000375941)) (lf 114912455598217) (lf 3195139) (lf 918844281589432392)) (node (lf 31337759285257) (lf 48933972369429) (lf 3490121) (lf 125352782102624)) (node (lf 4228259887) (lf 15772442787) (lf 918844280247222296) (lf 1103483074781839396)) (node (lf 1432179320012849198) (lf 974931) (lf 8855256909476329340980) (lf 5460866824533992112136))) (node (node (node (lf 106507) (lf 828753597209968678) (lf 106507) (lf 106507)) (lf 1495237412451287052) (lf 3260687) (lf 8855464086054305038408)) (node (lf 15369281699) (lf 103367511432038939215151174) (lf 3277145) (lf 134699301388296)) (node (lf 3691421747) (lf 131407143297191) (lf 981902372551442456) (lf 1130504672948715562)) (node (lf 46734412161093) (lf 1859763) (lf 1053941275965521972) (lf 74772696776712))) (node (node (node (lf 5435957261) (lf 7305793459875714990136) (lf 5435957261) (lf 5435957261)) (lf 7449747535) (lf 3309863) (lf 1080980466318442580)) (node (lf 1450149) (lf 66526426882073) (lf 3482023) (lf 134699570413580)) (node (lf 1499191) (lf 131407411765419) (lf 1116987273641295900) (lf 1103489673193881656)) (node (lf 8412670172896167501956) (lf 7986667575) (lf 918834387998048310) (lf 7305577262904345001996)))) (node (node (node (node (lf 872488965) (lf 8781478922788425629716) (lf 872488965) (lf 872488965)) (lf 44535120437257) (lf 1810621) (lf 8043744288718243676218)) (node (node (lf 116560313360516) (lf 936857580453101638) (lf 116560313360516) (lf 116560313360516)) (lf 16107839692) (lf 3350935) (lf 1080981566769725526)) (node (lf 26941055082509) (lf 14832853197) (lf 1116987273641295896) (lf 137999849668634)) (node (lf 16711622837) (lf 16108085482) (lf 8855256905078282829868) (lf 1130534361642156102))) (node (node (node (lf 13221666949) (lf 936838887815757860) (lf 13221666949) (lf 13221666949)) (lf 99739700883462732043010058) (lf 3211529) (lf 9150539933640156676168)) (node (lf 50031738724379) (lf 1531272257522401300) (lf 3178833) (lf 1117021358502264928)) (node (lf 7449468971) (lf 1603336999258325028) (lf 1080973869248479256) (lf 137999715909668)) (node (lf 1548465) (lf 679987) (lf 900818889976905780) (lf 828737101985136648))) (node (node (node (lf 1155085) (lf 891803991590617126) (lf 1155085) (lf 1155085)) (lf 121509793849541) (lf 3227925) (lf 1080973870188331080)) (node (lf 10846928735012479320070) (lf 135254360342726) (lf 3514795) (lf 137997836599304)) (node (lf 12550856883) (lf 1974503) (lf 117656200593432) (lf 1130517867088445482)) (node (lf 97926090784102505085681668) (lf 2007269) (lf 1026919679543509044) (lf 8781541966586139164680))) (node (node (node (lf 1543675923) (lf 891813887195267128) (lf 1543675923) (lf 1543675923)) (lf 6375989319) (lf 3522861) (lf 1026937271729553492)) (node (lf 1515697) (lf 66526426865737) (lf 3408249) (lf 1130496974890811412)) (node (lf 34638307581975) (lf 9224435015574619766954) (lf 1116992771199516700) (lf 138001058086968)) (node (lf 98531217785703672605851654) (lf 16577781943) (lf 9150548930943806783542) (lf 6789167508031340363788))))) (node (node (node (node (node (lf 286727) (lf 76972122898444) (lf 286727) (lf 286727)) (lf 1035945575462789314) (lf 136905708437688) (lf 1053942375477149750)) (node (node (lf 1220629) (lf 101161378709560) (lf 1220629) (lf 1220629)) (lf 62127843418185) (lf 3391797) (lf 8634058128869695373398)) (node (lf 90068884478223274941366282) (lf 66526963769369) (lf 3383707) (lf 137999849668630)) (node (lf 135252279746726) (lf 16175177933) (lf 1080980466318344220) (lf 138002668585022))) (node (node (node (lf 2483134469) (lf 828753594659684374) (lf 2483134469) (lf 2483134469)) (lf 114912455614661) (lf 1040505) (lf 1116994970223116346)) (node (lf 10256777044238822162438) (lf 14430150867) (lf 3162439) (lf 119855223930970)) (node (lf 97318390292621) (lf 69825364451415) (lf 1116991671687872536) (lf 138002265882650)) (node (lf 1414162721943142426) (lf 62129856716849) (lf 1116987273641721900) (lf 134704133767248))) (node (node (node (lf 581639) (lf 6789194543922755797030) (lf 581639) (lf 581639)) (lf 128657491853515) (lf 3178765) (lf 9150548940839411433544)) (node (lf 2885984291) (lf 9003002017000365523092) (lf 3391829) (lf 1053967665586847844)) (node (lf 11216124826914795126800) (lf 1892455) (lf 963886874261880856) (lf 1130504672680280102)) (node (lf 5033730115) (lf 2056439) (lf 8043744285419708792884) (lf 7305658325498614562824))) (node (node (node (lf 11543879812) (lf 93464797315114) (lf 11543879812) (lf 11543879812)) (lf 121510062301325) (lf 3293463) (lf 9150611993433217990732)) (node (lf 126456052375714) (lf 66526426882133) (lf 3506533) (lf 1130494775330652172)) (node (lf 31339638464533) (lf 1876169) (lf 8456503320) (lf 138000520953904)) (node (lf 117111747322053) (lf 8121147495) (lf 7896044233139708969014) (lf 666609712409772044)))) (node (node (node (node (lf 1204357) (lf 6272631656766815633428) (lf 1204357) (lf 1204357)) (lf 44535120453701) (lf 2056429) (lf 8855464076158700388406)) (node (node (lf 46732801187861) (lf 108857557303358) (lf 46732801187861) (lf 46732801187861)) (lf 101553310987325458780586000) (lf 3522869) (lf 1026938369496318038)) (node (lf 128655344107691) (lf 103972048137830297584074776) (lf 116553869918232) (lf 138001863180310)) (node (lf 66524279136309) (lf 1957999) (lf 136347495694364) (lf 1103490773510832196))) (node (node (node (lf 10000343173) (lf 891820483057057814) (lf 10000343173) (lf 10000343173)) (lf 114912455614601) (lf 991329) (lf 9150639005135377612858)) (node (lf 31337759301641) (lf 14698602707) (lf 3293511) (lf 1117012562812010586)) (node (lf 8707709976289488437388) (lf 7181475939) (lf 100064014286872) (lf 1130494776941264932)) (node (lf 1548469) (lf 16175177937) (lf 1116987274044571692) (lf 16845095000))) (node (node (node (lf 9740205138888510980100) (lf 7453313359374526644262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 44535388921869) (lf 3326221) (lf 1080973869248675912)) (node (lf 15235113123) (lf 52232775720983) (lf 3359063) (lf 1117019159881777254)) (node (lf 16174686381) (lf 13208400238163494748198) (lf 1080980466318344216) (lf 137999850127398)) (node (lf 13624729795) (lf 2056403) (lf 963869284760207412) (lf 828737104132898824))) (node (node (node (lf 9961593105863934033926) (lf 891809489148756016) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 5436465227) (lf 3211559) (lf 8486466160781729382484)) (node (lf 1450151) (lf 53332287348761) (lf 3457387) (lf 137998105034764)) (node (lf 1387139475112755220) (lf 1117024664420122824) (lf 1117019159478976536) (lf 138000521216048)) (node (lf 7822338331541218279556) (lf 8523800663) (lf 837769594705231926) (lf 6493920523659648335884)))) (node (node (node (node (lf 1597587) (lf 7231952420594004721684) (lf 1597587) (lf 1597587)) (lf 44535120453641) (lf 2007229) (lf 1053942376819408950)) (node (node (lf 98966046916740) (lf 936856480941473860) (lf 98966046916740) (lf 98966046916740)) (lf 131955422757064) (lf 3162431) (lf 8855464093750886432854)) (node (lf 26941055131685) (lf 1126020867820241098) (lf 136347495137304) (lf 16845094934)) (node (lf 1515703) (lf 69826438324303) (lf 136347898544156) (lf 134703462678598))) (node (node (node (lf 11074117765) (lf 6789149506826970382372) (lf 11074117765) (lf 11074117765)) (lf 13490495625) (lf 3293443) (lf 9150503904843137646664)) (node (lf 48929945329673) (lf 48933972254741) (lf 3162443) (lf 1080990361923141728)) (node (lf 7449485359) (lf 1876069) (lf 954873077803057176) (lf 1130504672546062372)) (node (lf 1432213954964701230) (lf 974899) (lf 9150404814656219037748) (lf 666607513118081032))) (node (node (node (lf 221195) (lf 8781478932684030279718) (lf 221195) (lf 221195)) (lf 1495239061920055308) (lf 3293455) (lf 9150611991234194735176)) (node (lf 15369281669) (lf 135254360342726) (lf 3359067) (lf 137997836304392)) (node (lf 3959857203) (lf 16175128805) (lf 117654187327512) (lf 138000118300714)) (node (lf 55530505183301) (lf 1728691) (lf 1080962874132398132) (lf 882780300064096264))) (node (node (node (lf 3288473609) (lf 7453367412465659838520) (lf 3288473609) (lf 3288473609)) (lf 5302214727) (lf 3162411) (lf 1117009263874277460)) (node (lf 12416491657) (lf 53332287332425) (lf 3359091) (lf 137998105296908)) (node (lf 34638441930791) (lf 9224444023324234498250) (lf 1026919677798285340) (lf 1103490772705525816)) (node (lf 1630279) (lf 16712130775) (lf 8855392018564662329398) (lf 666609716570521612)))) (node (node (node (node (lf 1409359877) (lf 882786896731209748) (lf 1409359877) (lf 1409359877)) (lf 48933166948361) (lf 1126034063100707004) (lf 963872583295090746)) (node (node (lf 47832447000599) (lf 108857960104006) (lf 47832447000599) (lf 47832447000599)) (lf 16107839688) (lf 3547567) (lf 1117010363788755030)) (node (lf 1351106279510458404) (lf 14832804045) (lf 900818886352863256) (lf 138000118136858)) (node (lf 2039993) (lf 16108085478) (lf 9150404810258172526636) (lf 134703731114058))) (node (node (node (lf 13221798021) (lf 7305793448880598712356) (lf 13221798021) (lf 13221798021)) (lf 99740291179273090748661770) (lf 3227913) (lf 954873080621727816)) (node (lf 15944730714125) (lf 117112149942421) (lf 3211601) (lf 128651317035104)) (node (lf 4228243495) (lf 1603336999258325028) (lf 1117002666804314136) (lf 1130534359360454692)) (node (lf 1515697) (lf 1666396739890462770) (lf 8412670159695316156468) (lf 891787497707847688))) (node (node (node (lf 42334217805837) (lf 6789194546121779052586) (lf 42334217805837) (lf 42334217805837)) (lf 112713566560397) (lf 3162391) (lf 1117002667207360584)) (node (lf 10847144907794593103878) (lf 16510542022) (lf 3375461) (lf 134699301928968)) (node (lf 12282388643) (lf 2040039) (lf 119853210615832) (lf 138000118513706)) (node (lf 97926681115943859833552900) (lf 2007253) (lf 9150639001836842729524) (lf 936823495592640520))) (node (node (node (lf 1812111379) (lf 891813887597920312) (lf 1812111379) (lf 1812111379)) (lf 7449731143) (lf 3178801) (lf 9150621005030519259220)) (node (lf 1450121) (lf 48933972287513) (lf 3449251) (lf 1103483073708097556)) (node (lf 101167352135846) (lf 9224444022773874507946) (lf 100064014286876) (lf 1103512762938409016)) (node (lf 98531217821735768226848774) (lf 16577650871) (lf 963870384271835190) (lf 7231952416195958210572))))))
set_option maxRecDepth 524288 in
private def p13333 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc9c30040cb82fa0b7c0408057027e010400080af072e032c06280dd08ea11c426d84fb08ae119c24c806f014e0ca40dc43978efa06fc3b740e1829200dc0be83d1078e062416f813f008201dc07084630f66015c09f8409081a11b43b081a30bde0e5c2f5446d881610242068113021e006408a8249119a09ec3d14463808204fc0be807701c20b7c02b83ab08c61094140871e88c7102420688e1024a045408740e188120e841ce83470746179c07042df827e1024395848308da11c428084fb08fe12640dc84250e5a0e741d182df0e4201dc0a540cb8756068c35581bf0eaa032c39b43ab8816103429585e8806f1c940a4878b0a6605ec01b877285bf10241d540378e4a015c16f8041081210340df86c700ee04cc302878d0502233408a810f0eae118c08b86ef006e1ce2302c13308120e841ce83470746037c2f3c8bd029514ce16f80410a66037423a84db08ce180c05887888a6710242068133027205043b387570f1a043c0a7839c872f14cc070847509b6115c037839711d21eca299c409068e0e541d087b28a570f1c20683cf0bde0c9c16d85e682931d3c39f87490e3a015c0208409081a14cc3a8839d074614ac3a0810f022a05443a18077026a0522295c71d0e92068c09d84090a661d441ce83a30e9e1cfc1e883c7031210343028743037e1d1c0bc80af0a55181638e8057008201dc0a481150232045c37380370e5d14ce3a7874907a20f1c0c4871d0816102420683cf084a18143a081a30bde188c18885330e9a027c46082e10c3d18163a78749084a050c39f83d1078e062438e80570082102c204840d0226043c00c811504921d34188860502f21d1c0df874300ee23323c0c0410f010b7e204840d0186032416f47818042012a3a5c13b02621d9a1aac35507411cfe20584090e950d4e066875501d61cc2100c40b08121e1446082490f0600640e182d30402039a004c78d0e7e05e40758780800710241a983a08003010400084db08ea0374004800311b50006020844308ce0002399c42503711c7e03781b908aa13cc24d471b824e1b8237dc40b081209e413e871311821c42363c76702fa1c2a355c409081a1ccc46e8752824b1aac39640cb81960492355c1a30ec512c624e84b0824f10242068127021d0eae1d5839c824b102420681250221185e21386c880c301040388061009a181e21f844a8c07020405045d5885e194a189c2a506420c4a2d9c3210d6916b6261849d089d11ee0948036886f11ec00684db086d16861d6839c8b3710ac2ea450588ae01ba263c505098d0f0e0ab816a85bf044c3ab41678e4a0b7c0b3841107861c740e081970b350f0e20880cd0786065c0e043c38e4a104420783c3025a03ac0e043c3881210341e185a08b37102c20487050e5605f430b86030646181a241c0450812103446780dd09061c7a16fc167029a1c9416f83d1078e10242d681b30b36065c47643c38b5a06cc2cd42df881210340a685a082cf0b7c2d980fd0e4a102420681150e46043c38f8167117e05dc38d86c70e39059e2048115081a043c38f83d1078e17ac0b380e903010b7e2d983c30812103416f819f0d551b1e08b80ef0e4116ce39285b3022a1024206810f0e3d16ce363816701f2059c07a83c3882207020b3c11508220f0c1e883c70e36045c08d87210dc603f40b888ed0e4610242d981670df523b607781808d8f06cc36380f9117f10440e0872301d205dc38e46c787a2102438d88bf022e178439080d30d8e03f41b28723031e1b4237dc8cb0df51c9e38f83710e4d23a620488e88e9709f413c874a91d30e841ae839c8dcb23a437286e88eb3102c204875b11821d62475c4fb08e123a608e81190e6110fe27d843e8e971d34460874a8de3010c0378433014d124e2838492848f102c20488c1048e1bc412d879491cf0b3c34346e5822e1b9246cc02f00a5112628184488d57109c3174421877e236426f406788421aaa01bc03700cd11e6281847891cb00b403348d788a601ba3cdc4fb0955120e061811288ef102c20488d688c7016408c8073000d10e6460879a8003012c00080a082930524037443388c613ec229414988ae0524083c4390905001e09b840b08120514466847f000e010c02384330e121c4423b88c1020e0dc438948e380ae016438f445f8a02117a066c40d081203340894201868e0802470c8cd11921eca46fc50108d923760658112894f140425348db8142012c22f85010875116e281845a91b3141c27b48d784b6091a46ac46701920374469c43908e9234623a806f0872115a467c0c901b923360a2806f08fe140422848cb806a019a464c40b081209f413c879d8f3a23043d244d787be079c18f82c0899f0f7c20340c1817a0302243c16b09fa0fe6282848683330fe41ed8199080d131628384d685ab0b542628507099d11ae235848989fe1222463c2e505730a8415c48c5883a0702461c1cf048523060e78248917f0f840cd81af02e122f6236850108fd125e2808496917712b4232c4f308c922e6137829285bf1024206863085b30b7c1e582d887f70b6c16c83fb116d22ce0e688b2916f089c0e58204916b08d402948b384b2090a458c22f040522be066810c89c3141427048ad85560ab400d48ab819a039a454c2eb050a088a2f8c2ed05e217c2453c287051a198a111c1f90445) (ReplayFast.packedGroup 6 0x5fc1e68186806f01e401b405580aa0182010c0550041013e020804e80970104025405180820142026c0410099011602280dc80cb0154032423f80b608fa0fdc04703f507fe02381fe814f010c05340a38086028a052c043014908f602d823c80c70154031410980b204221d5c4ff09c50e7627d84d2872f13ec22e41898a0206221bfc50109e10df628084b686f7127c2474379893e11f21bbc4dd09950d5626e84ba86a7137425a434589ea13ba194c4f509650c6627a84e48503141c14043178a0e13aa16fc49d09850b2624e84a4858f13cc26a42c589e61242006c50300190b0e28184a2858313e41df428189ee0efa006c435001909260d1813b036901be022806e8143020402180a0848f0fdc267420188120de20d4c40d035107f61ef82c283ef102c18c41f388120df20e1c40b062d06e61ee8344836f0f7c16441ab87be0b120b9c3df058105c61ef82c682cf10241bd414988120dfa09cc40906ed04b61f08172824f0f840b8412587b6101a089c40d035503ae0e782028007000c36c40e980061b5a070c0030db9037e199801a819b00640f940cb806622d2064c04501bd031e1d382908187129c21d406f8272233a036c5030971019e0378433014500de10e828e800305f40004021803a0192004c4bd0521000e204800300ee01c403c80090e421b8c39484770b42032a004c00300f201c403b8037081610242068009048e008403380c700da1e2c3d187b30346030a036c0c70042000c03880790012091c2058409081a0324310862300da1094075406d8042103420580c9006e000c03b80790012019c38c806d0c3a0b3c3d840c9818e00dc001807700f20024033802100e2091c20583c708120f3c0d1870d0f1a1e141b882db11ce1e22063c037000601dc03c800900ce0084066840b0eae1c243b08763084a01b434682cf0ebd01b61e383cf05b5019e204839d00ce1da41d687948043000c03880790012091c03b8037019a0f1c20683cf024e04940b381a3004204b403687a3084a0b6c3d082cf0c3d01b60048037000601dc0388079004204b40668125024e068c0b38409081a0c441b887af016214c2010c409073a019c06387948013000c03c8071006e033420583c7081210341e781f705c2044c01080c901c2068c310861d0c4603a41b8842500da002438b40e98f660b4c38c40e1879e0f1c0fb82e1081610243c5870d0f1a1e1c37782d308ee03ac34340c9879e0f1c0fb82e108161d5c38487610ec60b4c212868c8043044c1e783c703ee0b84001807900e201dc01b80cd0192059c0a481a3001201b418880210edd002607080090dee11dc3d44009881a0022070c6f908ee1eaa036c7a50f4610940704021806e0334001807100f203240a481a302ce0204089806d11c6072418887b306e20084074873c82931e2c3c386ef062205220b3c1670dc211dc38a40c98ec21ba43ae831108ee1d6a063c3ad0dd61dbc23b80c88043010401080c7086e04220b3c71706221c4a096c7b30622102c204879c824f102c20487830f1623041888784824b1d64188876081d70dc43c24003806e03bc00140e1879e0f1c0fb82e108161034311861f06220b4c38940cb806e03340b387270e59001e21f84c08007001c3b38037019a001c3a987210346102c204840d00061da4460876b00ce1dc41b884230c61019e20483548007001c3908037019a1d4c0d180030ee207dc1e3840d079e1c2c170876f00130b4c212861e800f00dc0018037019a238c020840b0812049c00387250f1a1d5c3c5870d0102019c0704007806e03340938009000e09ec0654007806e0334093800911c60104037845108aa1404279847f0936001c212872b0ec21c5c0d181b502f21df407581c30e79001e01b80cd11c6049c020806f08aa13cc24d81b7000e1c240d18704800f00dc06688e3024e0104037845509e6126c0dc81b708a2140423f843b001210442078179000e1d541a980eb004204b40a2804b0dca02a446586fc800f00dc06688e30346059c0828006801300dc06688e300821d8c09287190f662324037845108aa1404279847f093606d400481c3822e0512065c40b08120a0413f80ca81c30384037845309f612ac20584090f0a080446081750f060b4c378418988a201ba0a4c4770f09049e3a581350ead044e001803681c3102c204827904fa1e144608782819710e43d140c986221daa061c3710c4100de01b80410812103438287070e2e015c06186fb01921c24089801901961c640a0812701c201dc038871b0e15049e1e383cf068e0d2438882db0415032e01b87050e2e102420680c90e121c1c08786fb0186015c02083a1073a0d1c06580e10266053c38540e191a2037a064c0370e2e1bec38380c30e0a015c02084090272032438c83a1073a0d1c06f847509b6115c03780cb80ee01e438583ad0e29032601b870702721c5c37d870508161024064871300cf0c441b880668193030c020840b081223041248711038607341a4870f042607f425784db08ea037a061c409081a030c06481130e1100de1e883c7029200dc0be818905be0384065807102fa04fc0208329072e1dbc37b80af024e180c46a8760865302040be813f0082102420683ab03460ca406e80c3018a044c355873108f61ba2194c40b08ea11c426d84fb08ce126405381b9064a)) (q (ReplayFast.packedGroup 6 0xf261ea83c90305155e31085570d4918b60fc869e8953217c41c811d0ff9101e4218807023a21c205ac029080d02ae25480b501561f022efc07d014507460e8824285db0bb433545d38b7604142ef45c7821a07ca2afc55f0a6e0c1c31d455f86020be429d4557864a1a2a282c5d30a0a1a0433b45558c5e0e5431642fd8aaa0bf42e345558cbe1a0c17b86c485fb0bf417c86528a8f15542af83270aad140e28185468aa71584190855c87e30e14204841e87cb0f941f842e58aa61a2417f82e50ab9154e339855305e618fa344c64905d215022fec42d0a9d16c62148540832316e40c885288a47072c10341db83b6148a296c4290b790fc61f783f10bf9148e0ec8636891314b42d881910a450eee0f181708757065c2f3433f875612240b78169010e0eec19f817084db0e1c136468786020b9c2ab460988521822342c09f105918e61a984e6867f074c19f45e986460c94344455586460c942aa412181a612cc090837909d1091e0cf82468907034c241447181a617a2151c155054611c22a3c5470c720bbc29b46798cf2190c174853a8d030c1431e467985ca0bfc2ab454785d60c142a345d38ba6141233ac2f905fa0c0429d45d385f60bfc32845c78cf20c0c31f452b8cf20c1c2a945058aca14fc17b855085e30bc4282852b0b8d0bc617886750ba50bc6336867705e218ea33ac2e705fa190a2e9c65105ca1a4a2e3c67105d618f229cc5390ba60c842e74539864a0c8c2e342ed860e0bb418185388cd719ac17a83090c8519ae29d82f10aad138e0c984e28cc7225c44e82130fbd14ce191853288ab0c6c22a41e983d205ca318c3bb02d9188e352842b0d5d188619383230d2514b60c781930a59187e1ef8387063e103230ec3270d1d1816154831b03ed053e0a7812e8c07197c21586508a97132c2a54601807e07c22f7c2d30ff117ae21786b48a1b0cc41ca850c8bd305540b445e782a607022f1c3fd030915de27d85768bc305540c781688baf16bc21585a6899710bc26544fb885e13ea2e2c663085619aa2cdc6cb08561aca0d4c59b0bc105760d6815d035116fe23d816c8b430da427fc4ff085610bc34145918b0a1b4421586bc8b0b10bc21386be8aef165c215858e8a97179421585d889eb006c04b84f48a670c943424531832e0182297c52f085210ac33a452f8d0210c433c44c7898e14bc21484270d8114be26386c3085a1b12263c42b086210bc36943bd877a175c21485da877b10ac21885e2857713f41fc84c702d60ef415d4519811e023428c450385f6140a295c2ed060618e2004c07b0011147e215842f0c6514462e284290b8114360fc834a8a0f0764463450585ee0be417186468a070bdc17185388a030bb42a344ff8cee109c33c44fb884e1642265c4270bb50eb6213852880ff01e41d6400580f20012032c07f0995009e0138064880f01d42034055803a015211ec26f04790086038802089f300d413344f786ba0dac10244f5839a05c2279c0d30241115e22b820089e3023c28f82fd0a4d13be287850d05fa145a275c0b90f6d04fe062813f008913960e5820289c714bc294818f0ae508f60e3824d047913761a8820489531eec057880a866b086c129802900ea09c40e28335094612a43cd82c30982077417d828e866b086c129802900ea0ba417781dd066a0a3a26dc2e905de0bd433b44d7806608dc02941418692050226ac31f02e1134e10787de899f0b4c05144cd84b222cc0f7c45103dd132e01280bf0125130e18f82a702e1019608e8064897f12fc3e6821f10e912fe10c82110f9512f6069816f08f60d0225dc217104512e61ad81f0800304fc00044b7863e10fa25ac1c9047912ce0698340895f10c414844ab82d611ec19c445388a60aba252c2c303b9001622084ad042e07ec002804c8947071410881fa8283050406443ad851e0eb4260449f805a014a24ec013003222b40d5449b839a090a053c081014d126624c849b0a2202342c2449b8112023c2a544998a4615dc04585be881b10340d6841e87ff0cbc19c43b787fe0b6a1dac3b5076e11c224ac1d7067112461aa84e6891f1f0c42582131099120e197833b08a7114c274447d867611ee18c848a88ef05540b54475865e0cea238c2bb02d60dec2664345868a1252236c319067110e61f0843887ef0fdc092405980b204c4282418980b609e40c44463884e154a22ec7f701621f9222bc1490706090a1e3c31104790e6e01583c686e30dc41cd40678086019a157c32d0675027618b84de81370abc0fb400f813a003c04d4455855205ca0fac1cf040907b60f6801303e9114e1bd816888a30c6c15481fc85c30ffc1704443854e06aa21fc2a703f910e60d7841e825b06bc09641b983d206e221bc31d0482070a19ac2c3097d06fe0a681c0837b00e4034412b825621bc10f886a8257084c10c886c825300b403440df866a037a041c1bd037e232c01a812b025201a4041831f07be06f420f4435854e05ca219c60700c510961c181f281330534472404b80e20074025408381320274041812688470a9c26b440f838a07ea203c25300c50f4618f81fc875f0a7c1d7841e84cf099c03443cf88be1162004c18900110f1e15b8092877f0c7c20f43ad887e013a0c3c1cb045207c20bfc1cb03e1051622181070289037603988df08fe04cc08e814480c3) (q (ReplayFast.packedGroup 6 0x5163e7821310f903d607a81c0822f045c0a242b385660ffa20dc1350cd507ce28081f30a9d0fd61f483f48823104420d43bb8a1e166a174c2ab0775051e03a8146801304dc00442e785ce0ba20a2c07702890be61f58155090e10120b3c53302cd030604480c0855b183417c85f881af109c217860c81ab0ab406b80d500350b9e173866f05ea1532173c30105ce1562282c1ad0755059e28286a0819f033c0b342d585aa07f2294c42d0c2d149627586028a2f06bc2b744eb884e1752191c47306460c9c32144958856193a0fbc4270cb100f60fb803c87b30f6424a824f049a1ffa24ac87704a620021ecc8031102094443c41db8c7a076c32b40df81be0f6221cc4eb0929106e20d843883c7078c1ea41c5838a0772249c387077d11960ec832d08c904be1c6812e827f137c274849306f20dec09f4515884e18a2287c4270bd5141e29c85070ba106d62d384270b5102de0da80b68a1722241d388688a131ac434b83250d91141e2ed83270b91141630e86b48a070c8c1908648877f0f7c1df450183e614540478524801309d4004411982320002279c8bb010113ae16582ed0ca20bbc29f449585da156c32383050d250f4e1968494837307a41e981b8830f0304352403f807e0d0c0c3408b89d619fc04580890b8513ae2a88517011e149a26dc42b0d3d0fd61f283f50c3509ee2ab86ae827b09ec09e40c784ea031a25ac2770969028613880a087770c7c1dd44d580e21a02264c0ad0c5d0e2e166838a829f0e240a743818702171a0a7c1b1029d11ce320864d064a192a113c227053100f604b800f007a11520a1c1430e6511b631c88a888cb1194283446b81ca14c2233c1ed103d119623684c882ef06c40bb4223851a088a0cec33b08f6067222ec39f02710fe628186790c761524179866c87ab0c7c0b9419d82ae05b2093c1af033a049c1e68124878f06cc2d143758052077433b806286e7034c27083f90c620cea1a2c403098d0b0619683f305810c1e116829884f309e41e341a586e60d140d242fb83620e242054035806a01a2171c42f0cc90b162ab86c483d707ac26a41ff802e004c04b41f383e6022c046857883e7161c04485c0836b136c0da8301060e19b20dac4db0d26136c17d8670834f0c8434e41a18d4617a435640b7834215942a882e30ab502ae1ea80ab034e202405b87bc834f02c405687b883430684343854883430be4280418387960f5c0c1419586c6131a0bec105095105de0a881c0828f111c21d847f00421a0c1438146827f055c06981a7020a13cc05f816c81e30e5c04940b3870a042c0f940ab815602cc05d84ea81b70d1c0ff404f8046087402740a783961412052c37507410286107840e800303c43f987e508ba02943f5817d0142119c46980a50fd605f4000813f00ee1fa407a87ee814b029c052845d0f69029e06d80a681e302943da40db81e203cc3f980ed0f6a05dc24b87e901b605e43f241778876143c07780ed0fde1fa403b878081431f9405087e681e303c43f840db80ee04d40a281b5022a045c3f681a1115d029e07787ee814b02943fa80a70fe50296285823101f61fa43f981010fe211ac23982c508ca05dc06d87e50fee1fc40598061032a17c405240a781e61fac07d87e902021fc4235847308ca05dc28480a70fcd00261d38008814f029c3f24521874e051a28cc4270c41144e11682028a1f03cc3da450b81e61faa284c5ef0fc9013e03c804e8a0b08a426e43038a0a157c33a8309060513c627f854b011e15da277c5d7084e0dc621785a886830d043d3429580f2088414a800700990a462d68290827b04f41b844398872003a268c541085614ea08cc11b02322042089c1ad0225058e00c801702c5124630380208683085c3cb425784ae12441a044638856186a210c4a709a1030e06181fa856b1494214852881730ad421080b9016e065c34d442187be0f841ed842108c613c4290446388420f7c04784630b1110861ef83e107b6143c28b8509084e146215ac3e107be0f7424c83db0bfa0adc15a868f0d56023c28b84ef0a160fac0aa83610a260cb421083388d571a3c1f083db0a1213c627883e107b6149c1b5842d0a491a3e1ed83e106020234045857a8bfb0f7c1f086ab0bfa148405c80ad016e1a3c34dc4170d351aae1ef84170a1e02e405680b70d1e1a6e36d80ff03811a3e08086d48bfb02242c483df0d1e0dac2fe468f87be14dc181c3030a9104ce1ed84c6819304cc064468d894e1282345c265037911262248062878701e41e145738aca10ac2b9468987820f1416d458987b60f7c1f085c30aa202242c4467f8b1202342bd45538a8e154c2b341a782ae04140d3456f8336179a0f4c31f03d105160a2878088170f7c205831b083d0b5601e817285730ae415082d483ef02140fb42e98d3615bc174867e8d0701c402740a3863e06da00ac015012d020604080a289cb089c2724681803a0132098c131029519de164844e8417073c10541bf836206fa23bc08f08ed033601f80cd01b119ce01f80d88cd701ec13988cc818f01ec063462f859e177a1c5c27d094507ee13b81c903f5033e087810d019e04e2122c37504890c4e05e8312800b09c400241b9871606e2013c073004d13c604584f088d705dc09f43c3843a008c02640c1818211ac1e143d58156206c3e780a91055) (ReplayFast.packedGroup 6 0x16da09ec427078e167a09dc27b01ba039607281670d310466069811882730a84160411981ea16da087c35104110436137824d006d03960b3851681c719542148658814b12fc0a240778a8215c40fc855c8083038c020405980820d9c02c800f008206440208365032e006c05d80cf06c607042a1405980820d9c0208365032e006c02c82f1103601dc020836303e501de1b2808a80b301041b28197003602ec228819104f6221a020c533033201040cb80bb0036127c402846b06de0e8c0a9886900e60164021882a8083066405d819700361f3c020846b06de0e8c0a9886900ee016600d886902ea21cc09a814b0412221c23f810710fa125c0c4827d0286220c02c8889014a2182071c36306ca131a06cc66308e6085c10e889281ab07fc24e401b83ee0d8c0fb801b06d20eea067c147037203540f440bd8b261774047867c8137000408c811d102900f62ba80890a39006e0c581f702ee07dc1ae801b01b207dc01e80f506d21414045854b0bae034c144842b055900f600d80d9031600f40fb836b06d203d419b800f0116026c18180ce8137026c1b4836b060603d4045800f101a05dc1b480f501160d74282854b0aee175c31180d3017a0a24215863280c3060c170403d8036066405b80f5001e0364045803d066e062c0fb806106d6033e0ea846680c3060c21b403d803603640cc80b701ea003c045827b1049006e0cc801a803b10a4280401b830a007406c818b098e018400d82a701ea033c1b5835d040a0b8200dc0f506d6006c05d8177021e0e8401e827b106a219c44888a503460cea067c1ff05d101861b5815301ea0d7403082ad0a9616442bb85d7085604f4313406187120aea00dc3fd027e039418f814702be058400d401d81b2062c0678185077e0c7c07a833702ea11ac263815306d605dc212818300c20f2417080e3115e043413d80bb07aa07f44338835112221c412f88b30ce6236409d8249100e101c45187e1092e0072067c18b0c0a057407a80cf02a605dc462818300c20f240718381082214f2067c46b01ea0e7c0678385029a23140c183c9027210e412181ff02e1033e1cf80f5019e10640c180610792038c457845707ea0522067c39f019e090c00c833304010ab62d786d10b2e179409e863283b7034c0ed418f83ae11b41e9416182c2063a09ec0d302790a2635c8627065a067212bc2f707da07e419282b883ef066426341c183ee1b040e0865a84ab0b1436741c58a7e1b3a06cc0f501b1063e07285e281b3109c201842f0a96064c2b3403b807603620c2c505098d060634681c482bf06041eb82d4827f057c071818482630c0429540df915a037a074c45d0f2d037607a80e9084e0372074c0f5084e01bc201813f02620e340d880e90283187c26340e980de0c7c1ef842f09f6107c20586290d4e02f407481010e4504fe0a08403099613fc213813f09f605541f5832f08ee063c245848506320acc14041418b0a0504098806f03620e0a0a0c4cb068a109c201814106d60bf209fc57f055a063c2fc4131868a132c213837101a604c209ec13f08e904c621780d702aa048e229835d0d7501be0c8850f0806131c037842706d60c22037c06f084e11ec20184c70aee10bc0bb85670316065c04482f901ad01be21382e3084e11ec20184c708060e8c21785770b52034c02f836b0ca6075c259812104ae137c27384e905120c5c1aa837906f6095409185e10262120423f835d11d60dfc35d806f027a0f9c1a64141880610bc2bb84ff0282063a23dc403083b03d42a5441180320fd600b801309e90aae16583f483c7107420841478556078a00ec01d028d00f618d803d08a111761098790881311ec25941f3885a07ca184c42f09d60c242b343b7854e0eda15dc29908b906462018194831f023c1da82bb080905062ed818f0c19037620184e30321012e248804a818b031406e814081bf102406f4543852e221229fc62d0cbd076e0fc809c83ab07540ed453d84860e02143c05f04ad049e09382868a73046440743bf855210da1a6c32d06990c5605e831487070e0c1df442583ea081400c84248a6b10d405d434b8a720d2c29a453991161f4410c888c8697087c10887d286771554319409d865a0d2c04e833a884b0ccc1c041d58a72075433d410d821a10920eac1d503b2199a29cc1d703b219820fbc8a703ed0efe20483be8a6b1f54109888e8a670db4298c36b098d145e2d986a8840304341004301885e0c042b344d38b8a109c17142c588561ae213dc557058a09ec190869e81370c7404d449b8ad207642a7445d87420eca21cc49b08b90bb630d842b0c1507de32d8637051619420cdc1f70cad03d60cd80f4850f14f429a828b0a7503d628b80f481630e0c05840f581ea131a093c1270ac60a1c2a1426b89a61f0a05dc0bb0871049e142828d0a8902ee176812681630c7c13540af815e214c0588826815f02ec05788288a1b1f1c10887c489a7213410b885084030e7c10044738fae134c3ed411b906e1fec08d884486471f2442d821310b906be19184730a06194a093c127060a0bac2ad41278aca0bcc34940c9818a037406440f5824e06bc07a450188621a520d3c4310c1906860d381a0890f1a44215869c828b051443d43ef885217ca193c3ef0a190706142866883431a4436183270341069e2f481a70341)))) (q (q (ReplayFast.packedGroup 6 0x92c42680370ff601343e1802700e600c2013c04d0f86214c1688235000a204c03e800b109e09dc02d800900ce009c14d404d8016213c004807f10a500de014868b10a100a6125800b109e093c12687fb037a212a013c3b1075200a2012c4cf05a611a4258840e8017002c3fd8025005a2154429800510260024034825b04be2144425821b06560adc013830b059e209a013c32b04e6086c016806904960e74260828f00f60264423402590aa002c3fd885304761f0c012885104b601344268219059a001440980090d1601bc42582b7012e0e2a012c7c300f2009a005c23b0016013c42a400b90a600144098009004a073c01b884b056e002c45882cb104e20cc03283cf010100de002822b0066020a012c005004a212c01b800a804b21344298827000a204c42a84c911760e2a005c00510260094005404f8f8601c4013404d845a096c14c403181fe211a013c853109e001440987c3003e002401388510442013421d845f0992209a013c853000a204c3e1801f0012009c14c820d009a10ec253823310a6212c1c583071099009e0028813003e0024125825b04b21fec425821f004e009605f883280170014409800b00fa209a005c00b009e21440028813004a0174004885300c6073401880750f86009c26a8055049610f408a845b0126024415881650152213413880ad106e046c069824510ae02bc0f6836d0ad610bc1d28294815f06441b28367038102b61a180cc81530014409802500122144005885300c600c403a87c309aa10f422d8093056211041638027009e08a4125814d03da03ac14582cb03220c3a041c0eb03ea020c25b80a186b605fa041c1cd03de230a03ac4d7001500c610a80311099018e429800b10a201d40028813004a0024427824f00c6112c227839705be024c04187c30142085417b884d117203fc0538847074e215a050c005102600944288853109e093c03a8063089e0b7c1378057051d020e110802680172144425800b0436214a005c85110960024002881310a602d4225839700ea0adc1cd800b02e1013e4288075000a204c012800910a6013c425821b056e02d40b8844b001603c2027c8530746214403a800510260094027884f049e09bc031844f05be015c149404f8106072c42983a310a200144098025001200c442a832b04e6013c14a824b0f86230c019822b03dd020e0028813004a0b64428884d04e2214c10a83a300122154166832b028a0a5411b87c280a300cc0294031841a03ac0fa81cd000a0144018825d087e00cc25c4031841a014412c803080a307d44618605044e07b4428835903220d5c0e04037839a00cc11a84cc800f0f0c003810c806b087c429403180622142014c857026e211a013c4d500e210ca002c00502cd008e3e1800900a10016004802710a2214c00280230a76009c428805710a5008e1108082800b214c0138851000a00a44258455006a21340578022806b002411887c30786111416f8057021a213c10588c306a2092c42b8275006d008e014884b041a214c01388510562002401a884d04621f0c01183c2806b00a4425820d10a6009c42882b10012028405684ac80530834429802710a20ac40f3823704521f0c42680a9015e002426a8023815a1102002c0270046213421182cb041a214c42882b1001200d43fd8029109608dc3e18005015b0b1c185805786562152014c0a10052094c0c040238846083442882b1001208c411487c31096115401183c3118600d421e884f07b20b0c02b4085878609340e384a50879009e0138299010a02b442780c708aa030a063c20d1096071c1588009059610d427c87fb005209440ee84a10592129c22281fb09aa213411787c2815b02b442940c38012154c42a40ad804e0a6414e808508aa07444618173109a02b4057c2d1104d02b627c87fb109a0834425800904720ea43e1885709aa09fc21d84a7094502161198084815300d43fd409788420c32042c0270531020e46c87c2804f009c426808303ce22dc1ae829e809704740254083828e0f54153851280af071c0ee4027804e079c15f805680ff086416880c309a9015e429800901961f0c10c85410c0a21541fd8546804f214c004884b10aa20cc41382cf09e60e2a004c07f00122144013881304722362023c00f012e02140b9402790a602b44134009815e213402380271066215442480570012239404c81150836211a004c0af109a209c42a82d31066015c4248271008e009c14187470f8609ac03c80a9102600d44658083049605dc4238009026a215c46b839f0f36036a057c02700fe08c424f407f815e1f0a013c027109602bc26b87c2809f01d4148806280631f0c1108852804f1fec03a825300620834107821d109a1f0c07d805301fe20dc0098847023a009c26e844d10ae041c09b852080631fec01887c304a600a403a8175009e01fc22282df095d00c63fd8189002600c441b8253030a03fc4238027089e0b7c063885709ba060a0c4c7fb00a60616118818390a60cd4426417584e621520b8c25306e9059e07a800e8287050c3dd408b893203740454161841a082204dc09b0a710056008801482bf0c0c40d415d82ba053407a852c82bb05342d8801b031a0fba0a6c4950cb905260d981a4828b19240a2864906d210a43224145884e191a0a1c4bb104104fe21385bb0366) (q (ReplayFast.packedGroup 6 0x16942d5803d03ae205a023c01d0952026c04485d2805716542ba817d0b01007600e818d008d0076015804703160072015c047032600ac00d8462808f062c012841c808b1bfc380841e80730f94155869e805f06dc0178046806f10242384035833e0092019c1ed03e200e4097402586d203d4019801d0332009421485b8804b007401283f706be00d400e803306da14b401b84290b9d00de04f8044806703d401b801d006a0d7c1fb81990b6a009404f8033008b07e41798161106100de00e83f701ea172a019c36d029900761b480370066059409283cb06be0fdc1b6814d003a06ac1ea845500ae0a5c0d081ff040e036200ec36d07ee0fe4019836906da05341b2803702ca00741fb8199008a1424007881b103e126c0ec818d0bed011600e800f104900de1b48049008a00cc01a835f07ee0db41b28523006e1a5c0fc805d0ad10126022803303320d94307404583a600cc01a801d024a0f8c1af83f703320cb402483690c3206fc2ce837301a612cc0ce84ed09d20dec0b68159096613a41bc80d30bf60cb41b6814d009e076c193834f0732011423788eb08f212040848121023e01cc0a5404986d2055401a832d03a6007402485bf067901260198049031a034c0df851a8093055401a832d03a60074255403388520db40248033074600d41af83f70a46015402d86950ace07e402ec18d05e621f202dc3f706be0e8c02480330a46015401a828d00b615740c68305053e221202dc1f905d60a7c44d4055828a05742688653013e0bbc415404986ca0fdc0cc85ff0066074c01a8613065a0ce4273835306da17cc30682eb044500ce01a812507960fdc0cc8033085217fc1b2861300920db42f940498c1a063c2fa846507aa17e2019c43106da01240c6842900aa0e8c0ae8035024a0f2c1fb80570d2a00cc1b286b480ab0e8c0ae803506be0fdc0cc805b00aa0e4c1c8820902ba01540ae806300ba22ac03b806900ce219407680ef00ca2102034c15d0f7e05e41a540679156087c10c886301da03bc41f8065822e04aa031c17b069220c43df821f105d0176191850d043e086442c405b86be0e7a02ac20900aa228444c82130fc5015602a889504321f6202ac211043e1f72024c35f07ee012402a84290ca5015610480a4809304941e5801d00ae016c024805480b700741fb810f11b2205c40d881904220514168880880af23640d5404986ca055400e816b006a0e441fb848b06f60ca40248037028a04e431f4049806a03cc002834907220e3c07f804907ee0b94285822480ab236440e403586d20d7c01a86bb08521ada01ac42b00a900761b4801d06be00d435d805588621b3201ac01d06be10a421586b6803b0da41fb8035003a121a01ac055024a0f34043812d06d20db402b805b006a16f202dc125079a04b41e5835f07ee07e42888451035600c4283852305d6227a02bc36900aa021c09283cb00ae0f442974057810e0da41fb835f024a0f2c02b805506da0a5c00484510356148c02d81f900ba063409385531139017643e887f05e6154a02dc4d102ba06bc342405580aa016c047805d07ee163202ec05b011e015409283cd010e04b41b683650562160c23280bc80b7015409283cd010e04b41fb85cf06da0d942de84650bb9015609283cd010e04b402a805b07ee023c1b484290b15016e214805b011a0ac41b684d106d20d942b1849b04ad016e09283cd010e04b402a405783320da402b842b0c11015e1b48199034e186202ac42b0061014646c81eb00a5013e30a81f90bf5011e02381b6809b0bfc004401f87ce007a021c535060500de0cd836901c500d6214814c806711940044031877a132c1b485d8805700ac20e402d8c521454313836908521892015c01b031a182a006c00d0b3d00a60d883f0804f02242c74025856a0eb41b48526804706a41ca85e4803f0fb41f9869e801b0464308400b8036037424440098b4214ba003c10502b60522002c007004a0014114884a800b00144098853056e002400687c30016213c0128007003e0834042822d10a1001e00687c3004e212c01a8007004e212c00288130012214c22182b70a6d001e011800710a9008e013884b001a00d43e14007800a204c00687c3003e008c005884f000e009c42581c708760df413c8832800f001c428824b0531001e005884f004e212c00687c3001208741e1800708760df411e850310a9009e01281cb004e0b2c1014027804e214400687c30012214c1108855065614ea013c2990496209c01387fb001a1f0c03880051026007c00485df1066118405f8448804f099414c400d804a00341158050801b009411880051026212c006885110a60adc10d80090a6e212c005884f001a2144429821b000a093405180570c690036012822f000a003427288b70066028425b8298801b209c429884b004a08bc3a2874701f620dc00687fb005a239413381b1075d0036002881300fa010c005884f038e00ac02d8029001a118401340298016213c0e38251000a204c15b802b0062077c03e800901a2025401484588063001440984a10053117c013c4c910a90096012800b109e2134013846100da12d442a83111065009e4268827000a204c03e8009099e2152012c0051026209c03e800b109e213413b80090496009c42582510ff604a4247802510a9009e413802910a2) (ReplayFast.packedGroup 6 0x3c07a84f1098e00041c380f50022062c27f854b00f6008c015803f009612341bb806f0012003415e4023898e03d42a584ff0022062c02182a300de00261b5804e8003131c004806b0052008c000402981ea13c2011c4ef0aee017c26940118022131a006c36307760dac0144003801a03e4001400d848e004403e400380fa091c07a804d0012002c01683bb00460edc1538031005e00dc30f80090376124c0288003001a038201bc24709a500be019802f00b9000e2498051000500c61238010805f015c0198031006e06d2016c0f5005e00b4022404789de134c039857700ae0a1a022c247008a009c032404580460a5a016c31f005a098c21a402d863e091c02683b7054e00fc005804703a6130c2638087063e0eec004854b00e613bc01e8483067e01142c884d90aee232c1dc80b100ee08ec18a802c808f0134123800b00de0eec1db807d001213bc2a58047097900be123804d01ea002c03180f5048e01341dd83b700e60eec0a0883d00e200f40b4848b0632131c157802e801b00341dd806101a601240d9805480e7152c26380d3001213ba031c0f500c60196123806f003a01341dd80230aee0194044854a80cb13bc2a5807309a5018e1238027098d01361b1807c80470dac03e40078b22018c026805500ca008c003407d848e131a03dc06f0076131a022c0d308fa0112039c057097901c609f8054809700f40b54011802201ba023c089006e012a01cc073008d005601c8015007a0a04152806780e2019a030c13d00c101e6012807303f9016e28c80590642016a03bc0210056011a027c2ff009d01d60fc804e80430904010407386360082028c53300a1004607a801080af075c027403d82ae055402b4033850a013a004c36b01ea01bc00880270606013c0d8815106c60e24278800f0e0600f4004881f03da09a401981cb04c2053c07b81428013013c00483ba80a710ac033402786d605441c480270c3e044c14c810b07660d741d0402782ee01bc0c582fb004203d40168027085601540608052805b147c0164027804e00c2017c35d00d9005600a802e80e3005426d4027802a009a024c015009101be00a85728073005401c400d802a0032011c015004501b600a825480d300540e24067802a1a4a032c0150b75018e00a85b680c300542d7405d802a182a02dc0150d3d016600a86c480af00542f64055802a1792029c0150b2d013600a8598809700542be40258552008200ac19101ea009421385290ada00440cb8014804b009406e834503620eaa012c427004a0dc2023c1c300410116069816e800b001406f403f800a103201ec005083d00be018857b0b760c4c2e6400b801600742b9402b863a008601a80210c4500a60ec804e8043109c0174005804200a4029803d000a0f041ed83df078a0404118836101e61dfc3bb82dd008e0b9a014c0290042014c46c802a807b00840808062800b0014014c10100410016029800500420f041ed83df078a08c43bd82dd016d001602780050ef200f41ee83db06de0d443bb82150ef500160108239004200f4022876507ba0f6c027829b01f600a41b787350eee03cc1a380050192015c108877a807b0ea43bc877b007e00f43bb403f8042029c11887750436013a01ec21500b100260ec8008804310541ee83c107b60f7c1e2805b00ba0184027803f00960b5c02681d303da0964132824b03860bc43cb879f0de609f40e4805501ca09ec012803d004213f422384e106fa0ffc11f404d81d2087c10c878e80970184099868906ba082201fc7ad008a1db4030804f00ba016c1ee83df043e08643c9879903da099401f824b0dea1cec026804a80c7014c3bd405d87820f1436f82db00b901861b5813280bb0f6c1ef80b680b7017436f805d0f4e04cc02c80450266104c1d9806100ba0f041e2821d00b61e42030c13300ba1b7c022841307660dac0878341009d017609983c107b60f7c1e282db06d60bc202dc0a705ad01661b5804e80530f741ed822d0051015e3ba82650dd901561ee83db0275014e1f0801d07ba0f6c0058572808b0f7407e83df07c20114005800f0055011607e83db082a105c1ef841307c215cc00e8053001e0112029c01d010e00aa027c0350a49009e016858f030e009c01840498c56034c2dd404786920012019c6010065010e06b82ec807b00f4217801b084e0edc0048047080a03d401880430acd011e1db8130807b10bc00d84270d2a00f42b34043811a0ed201ec3e905ea1012015c02b0ef500ee07a8197002100be07a8561006a1abc01786ad0022065c06e83630d5100be01a842d0d5d00ae05c86fe80530d441b74025885e109c06e801b080603d401880d3098e141401681570245005606e850e802300440d685e6802300740088369002a0dac012802b00520d74212806100b100960a988c4802b054c462801d00220da41b583630a4a00940a9802f06ba00ac0148425007600540fe403b814a0afc055402f918a135c0174025801e022c0af4011802202ac012801480570f7c181877a802b0d741b1815302ee005401d80e7020500962f381e3076e0162008c01d01e600141b5849f01f600940a984d700a6004c27b8011118a09b402183a9100a20ec43e8869018a2222008c0fb06d6127c0a780530022044426b88d9004a0d8c00e852502a601bc01580470b32))) (q (ReplayFast.packedGroup 3 0x11a003c06f098e000406783bb0c3e009c03680050b220cc407a801d0076001c01e848309dd001629880110002000c002820700da003402d800b0036065c007887e801703d42a580010022004c30f806d019e03d400540158002000c033400b807a0eec1968001000601bc0058577011205ac24284c5002a0032009c0010022033c1b7400d80420032008c4c70002009c037801d00760d8c1dd84d301ea00bc023400580220ccc0098017003203d40008003008210040028163016603540ff81e50ce6078403c83bb0176016c03988428023000407a81cd01a9003e034807500a500360128038801301d404e400181ea) (q (ReplayFast.packedGroup 1 0x131c1ae819501ea01b400284c7000200541dd8003003e16440398007072a0dac1dd800900d9001e263805906d6001c26384d30776000401380f50066) (ReplayFast.packedGroup 0 0x6a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13333 : (runProg 6 (evenMask 217) (s13333,get4 s13333 0) p13333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h79 h80 h84 h96 h108 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z790 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s13333 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6995,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1791,(R Z3069 u127 127),(R Z5481 u112 112)⟩,⟨⟨(R u1 Z398 1),Z7754,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1997 7),Z3547,(R Z5787 u127 127)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z2258,Z3866,Z6132⟩,⟨(R Z1389 u95 95),(R u126 Z2800 126),(R Z4977 u78 78),Z6568⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7154 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1836,(R u64 Z3219 64),Z5562⟩,⟨⟨(R Z514 u15 15),(R Z7829 u108 108),(R Z514 u15 15),(R Z514 u15 15)⟩,(R u57 Z2086 57),Z3632,(R Z5817 u112 112)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2402,(R Z4789 u76 76),(R Z6252 u77 77)⟩,⟨Z1447,(R (R (R Z2877 u87 87) u103 103) u127 127),Z5231,(R Z6660 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7548 u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1905,Z3355,Z5672⟩,⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z2183 u108 108),Z3691,(R Z5850 u112 112)⟩,⟨(R u7 Z1148 7),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4848 u76 76) u127 127),Z6404⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u121 Z2949 121),Z5379,(R (R Z6760 u75 75) u108 108)⟩⟩,⟨⟨⟨Z268,(R Z7648 u108 108),Z268,Z268⟩,Z1961,Z3424,Z5715⟩,⟨(R Z942 u20 20),(R (R Z2241 u75 75) u111 111),Z3776,(R Z6036 u75 75)⟩,⟨(R u121 Z1277 121),(R u116 (R u84 Z2702 84) 116),(R (R Z4882 u76 76) u127 127),(R Z6484 u111 111)⟩,⟨Z1740,(R u126 (R u121 Z2998 121) 126),(R Z5414 u127 127),(R (R Z6878 u108 108) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7043 u75 75),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1816 u67 67) u103 103),(R u126 (R u121 Z3155 121) 126),(R Z5491 u112 112)⟩,⟨⟨Z452,(R Z7765 u108 108),Z452,Z452⟩,Z2043,Z3566,Z5793⟩,⟨Z1049,Z2262,(R (R Z4735 u76 76) u78 78),(R Z6188 u75 75)⟩,⟨(R (R Z1393 u75 75) u95 95),(R u126 Z2813 126),(R Z5019 u78 78),(R (R Z6588 u95 95) u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7223 u75 75) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u116 Z1847 116),(R u64 (R u62 Z3266 62) 64),(R (R Z5571 u112 112) u127 127)⟩,⟨Z548,(R u121 Z2115 121),Z3644,(R Z5827 u127 127)⟩,⟨Z1114,Z2418,(R (R Z4798 u76 76) u127 127),(R Z6276 u77 77)⟩,⟨(R (R Z1496 u77 77) u95 95),(R u116 Z2910 116),(R (R Z5297 u112 112) u127 127),(R Z6680 u111 111)⟩⟩,⟨⟨⟨Z141,(R Z7588 u95 95),Z141,Z141⟩,(R (R Z1923 u69 69) u103 103),Z3373,(R Z5679 u127 127)⟩,⟨(R u1 Z823 1),(R Z2188 u108 108),Z3712,(R Z5861 u127 127)⟩,⟨(R Z1206 u32 32),Z2632,(R (R Z4861 u76 76) u112 112),(R Z6416 u95 95)⟩,⟨(R u1 Z1672 1),(R u121 Z2955 121),(R Z5383 u112 112),(R Z6814 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z7693 u108 108),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,Z1968,Z3430,Z5750⟩,⟨(R u84 Z997 84),Z2246,Z3783,Z6056⟩,⟨(R (R Z1310 u30 30) u58 58),(R u116 (R u84 Z2710 84) 116),(R Z4891 u76 76),Z6508⟩,⟨Z1755,(R u57 Z3021 57),Z5423,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7084,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1820,(R u126 Z3199 126),Z5497⟩,⟨⟨Z461,(R (R (R Z7791 u95 95) u108 108) u111 111),Z461,Z461⟩,Z2053,Z3585,(R Z5799 u112 112)⟩,⟨(R Z1074 u69 69),Z2310,(R (R Z4745 u76 76) u78 78),(R Z6208 u75 75)⟩,⟨Z1404,Z2830,(R (R (R Z5041 u78 78) u112 112) u127 127),(R Z6614 u108 108)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7274 u75 75) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 Z1854 116),(R u64 (R u62 Z3278 62) 64),(R Z5583 u127 127)⟩,⟨Z555,Z2136,Z3651,(R Z5840 u112 112)⟩,⟨(R u7 Z1132 7),(R u57 Z2518 57),(R Z4822 u76 76),Z6356⟩,⟨(R u126 (R u96 Z1541 96) 126),(R u116 Z2923 116),Z5321,(R Z6700 u108 108)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z7592,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1931,Z3382,(R Z5691 u112 112)⟩,⟨Z873,Z2198,Z3725,(R Z5871 u127 127)⟩,⟨(R u96 Z1223 96),(R u116 Z2645 116),(R Z4866 u76 76),Z6448⟩,⟨(R u65 Z1703 65),(R u121 Z2960 121),(R Z5390 u112 112),(R Z6848 u95 95)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7727 u108 108) u111 111),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1984 7),Z3501,Z5759⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2250,Z3818,Z6076⟩,⟨Z1336,Z2735,(R (R Z4897 u76 76) u127 127),Z6532⟩,⟨Z1762,(R u57 Z3031 57),(R Z5447 u112 112),Z6891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7130,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1827,(R u126 Z3207 126),(R Z5507 u127 127)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z7814 u108 108),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3609,(R Z5806 u127 127)⟩,⟨Z1079,(R (R Z2344 u77 77) u111 111),(R (R (R Z4750 u76 76) u78 78) u127 127),(R Z6232 u75 75)⟩,⟨(R u96 Z1427 96),Z2843,Z5206,(R Z6642 u111 111)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7502,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 Z1863 116),Z3326,Z5663⟩,⟨Z562,(R (R Z2157 u46 46) u58 58),Z3663,(R Z5845 u112 112)⟩,⟨(R u7 Z1141 7),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4840 u76 76),(R Z6368 u95 95)⟩,⟨(R (R Z1578 u15 15) u32 32),(R u57 Z2945 57),(R Z5326 u127 127),Z6738⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7605,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1951,Z3412,(R Z5697 u127 127)⟩,⟨Z915,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3737,Z5976⟩,⟨(R u57 Z1244 57),(R u116 Z2694 116),(R Z4871 u76 76),Z6468⟩,⟨Z1726,(R u121 Z2964 121),(R Z5401 u112 112),Z6862⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7743,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1992 7),Z3519,(R (R Z5773 u112 112) u127 127)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2254,Z3841,Z6100⟩,⟨Z1347,Z2767,(R Z4949 u78 78),Z6550⟩,⟨Z1773,(R u121 Z3048 121),(R Z5472 u127 127),(R Z6898 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6996,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1813 u67 67) u103 103),Z3071,Z5484⟩,⟨⟨(R u65 Z421 65),(R Z7755 u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,Z2030,Z3550,(R Z5788 u127 127)⟩,⟨(R u84 Z1017 84),Z2259,Z3868,(R Z6156 u108 108)⟩,⟨(R (R Z1390 u75 75) u95 95),(R u126 Z2806 126),(R (R Z5001 u78 78) u127 127),(R Z6576 u95 95)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7163 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1839 u52 52),(R u64 Z3220 64),(R Z5565 u127 127)⟩,⟨⟨(R Z515 u15 15),(R (R Z7843 u108 108) u111 111),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u57 Z2089 57),Z3633,(R Z5820 u112 112)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2404,(R Z4793 u76 76),(R Z6256 u77 77)⟩,⟨Z1461,Z2878,Z5233,(R Z6664 u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7561 u108 108) u111 111),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1919 u69 69) u103 103),Z3357,(R Z5673 u112 112)⟩,⟨Z811,(R Z2185 u108 108),Z3696,(R (R Z5851 u112 112) u127 127)⟩,⟨(R u7 Z1149 7),(R u116 Z2602 116),(R (R Z4852 u76 76) u112 112),Z6408⟩,⟨Z1659,(R u121 Z2950 121),Z5380,Z6808⟩⟩,⟨⟨⟨Z269,Z7660,Z269,Z269⟩,Z1962,Z3425,(R Z5736 u112 112)⟩,⟨(R u84 Z945 84),Z2243,Z3778,(R Z6040 u77 77)⟩,⟨Z1282,(R u116 (R u84 Z2705 84) 116),(R (R Z4886 u76 76) u112 112),Z6492⟩,⟨Z1743,Z3018,(R Z5416 u127 127),(R Z6880 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7049 u75 75) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1817 u67 67) u103 103),(R u126 (R u121 Z3156 121) 126),(R Z5492 u112 112)⟩,⟨⟨Z453,(R Z7769 u95 95),Z453,Z453⟩,Z2044,Z3568,Z5794⟩,⟨Z1058,Z2264,(R (R Z4736 u76 76) u78 78),(R Z6192 u75 75)⟩,⟨Z1394,(R u126 Z2815 126),(R Z5026 u78 78),(R (R Z6592 u95 95) u111 111)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7253 u75 75) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1848,(R u64 (R u62 Z3267 62) 64),Z5575⟩,⟨Z549,(R u121 Z2117 121),Z3645,(R Z5834 u127 127)⟩,⟨Z1118,Z2459,(R Z4799 u76 76),(R (R Z6284 u77 77) u111 111)⟩,⟨(R (R Z1497 u77 77) u95 95),(R u116 Z2911 116),Z5301,Z6688⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7589,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1924,Z3375,(R Z5680 u112 112)⟩,⟨(R u65 Z843 65),Z2189,Z3713,(R Z5862 u127 127)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z2634 u52 52),(R Z4862 u76 76),Z6424⟩,⟨(R u65 Z1689 65),(R u121 Z2956 121),Z5387,Z6840⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z7705,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,Z1975,Z3454,(R Z5752 u127 127)⟩,⟨(R u84 Z998 84),Z2247,Z3784,Z6060⟩,⟨(R (R Z1311 u30 30) u58 58),(R u116 (R u84 Z2711 84) 116),(R Z4892 u76 76),Z6512⟩,⟨Z1756,(R u57 Z3022 57),Z5427,Z6888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7097,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1822,(R u126 Z3204 126),(R Z5498 u127 127)⟩,⟨⟨Z462,(R Z7800 u111 111),Z462,Z462⟩,Z2054,Z3589,(R Z5800 u112 112)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z2318 u46 46) u61 61),(R (R Z4746 u76 76) u78 78),(R Z6212 u75 75)⟩,⟨Z1410,Z2832,(R (R Z5046 u78 78) u127 127),(R Z6618 u111 111)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7322 u77 77),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 Z1856 116),Z3318,(R Z5586 u127 127)⟩,⟨Z556,Z2138,Z3656,(R Z5841 u112 112)⟩,⟨(R u7 Z1135 7),(R u121 Z2550 121),(R (R Z4825 u76 76) u127 127),Z6360⟩,⟨Z1566,(R Z2928 u128 128),Z5323,(R Z6708 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z7593 u108 108),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,Z1937,Z3385,(R (R Z5692 u112 112) u127 127)⟩,⟨Z882,Z2207,Z3727,(R Z5872 u127 127)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R u116 Z2646 116),(R (R Z4867 u76 76) u127 127),Z6452⟩,⟨Z1712,(R u121 Z2961 121),(R Z5396 u127 127),(R Z6849 u95 95)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z7737 u95 95) u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1986 7),Z3503,(R Z5760 u127 127)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2251,Z3823,(R Z6086 u108 108)⟩,⟨Z1337,(R (R Z2741 u54 54) u61 61),(R (R Z4903 u76 76) u127 127),(R Z6536 u95 95)⟩,⟨Z1763,(R u57 Z3032 57),(R Z5453 u127 127),(R Z6892 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7133 u108 108),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1829,(R u126 Z3208 126),(R Z5508 u127 127)⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z7823 u108 108),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,(R (R Z2079 u72 72) u103 103),Z3610,Z5809⟩,⟨Z1082,(R u126 Z2380 126),(R Z4781 u76 76),(R Z6240 u77 77)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z2849,Z5218,(R Z6644 u111 111)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7527 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1871,Z3351,(R Z5665 u112 112)⟩,⟨Z566,(R (R Z2159 u46 46) u58 58),Z3677,(R (R Z5846 u112 112) u127 127)⟩,⟨(R u7 Z1143 7),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4842 u76 76) u112 112),(R Z6390 u111 111)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R u57 Z2946 57),Z5338,(R Z6744 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7608 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1954,Z3413,Z5705⟩,⟨Z917,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3756,Z5990⟩,⟨(R u57 Z1248 57),(R u116 (R u84 Z2696 84) 116),(R Z4874 u76 76),Z6472⟩,⟨Z1729,(R u126 (R u121 Z2992 121) 126),(R (R Z5402 u112 112) u127 127),(R Z6866 u111 111)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7744 u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1993 7),Z3524,Z5777⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2255,Z3854,(R Z6108 u77 77)⟩,⟨Z1349,Z2769,(R Z4950 u78 78),(R Z6554 u108 108)⟩,⟨Z1787,(R u121 Z3058 121),Z5478,Z6961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6997 u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1814 u67 67) u103 103),(R (R Z3095 u52 52) u58 58),(R Z5487 u127 127)⟩,⟨⟨(R u65 Z422 65),(R Z7759 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,Z2041,Z3563,Z5790⟩,⟨Z1032,Z2260,Z3875,(R (R Z6172 u75 75) u77 77)⟩,⟨(R Z1391 u75 75),(R u126 Z2807 126),(R Z5015 u78 78),(R Z6580 u95 95)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7167 u108 108) u111 111),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1843 u52 52),Z3231,(R Z5569 u112 112)⟩,⟨⟨(R Z518 u15 15),(R (R Z7850 u108 108) u111 111),(R Z518 u15 15),(R Z518 u15 15)⟩,(R u57 Z2095 57),Z3641,(R Z5821 u112 112)⟩,⟨Z1103,Z2407,(R Z4796 u76 76),(R (R Z6260 u77 77) u95 95)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u64 Z2886 64),Z5266,Z6672⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1920 u69 69) u103 103),Z3359,Z5677⟩,⟨(R u1 Z814 1),(R Z2186 u108 108),Z3707,(R (R Z5852 u112 112) u127 127)⟩,⟨(R (R Z1203 u20 20) u32 32),Z2611,(R Z4856 u76 76),Z6410⟩,⟨(R u1 Z1663 1),(R u121 Z2952 121),(R Z5381 u127 127),Z6810⟩⟩,⟨⟨⟨Z270,(R Z7669 u108 108),Z270,Z270⟩,Z1963,Z3427,(R (R Z5737 u112 112) u127 127)⟩,⟨(R u84 Z952 84),Z2244,Z3780,Z6048⟩,⟨Z1288,(R u116 (R u84 Z2707 84) 116),(R (R Z4887 u76 76) u112 112),Z6494⟩,⟨Z1746,(R u57 Z3019 57),(R Z5417 u127 127),(R Z6884 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7064 u77 77) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1818,(R u126 (R u121 Z3157 121) 126),(R (R Z5493 u112 112) u127 127)⟩,⟨⟨Z456,(R (R Z7772 u95 95) u108 108),Z456,Z456⟩,Z2047,Z3569,(R Z5795 u127 127)⟩,⟨(R (R Z1070 u69 69) u87 87),Z2266,(R (R Z4739 u76 76) u78 78),(R (R Z6200 u75 75) u95 95)⟩,⟨Z1397,(R u126 Z2818 126),(R (R Z5028 u78 78) u127 127),(R Z6600 u95 95)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7254 u75 75) u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u116 Z1850 116),(R u64 (R u62 Z3275 62) 64),Z5579⟩,⟨Z550,(R u121 Z2119 121),Z3647,(R Z5836 u127 127)⟩,⟨Z1124,(R u57 Z2509 57),(R Z4807 u76 76),(R Z6292 u77 77)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z2914,(R Z5309 u127 127),(R (R Z6690 u108 108) u111 111)⟩⟩,⟨⟨⟨Z163,Z7590,Z163,Z163⟩,Z1925,Z3378,(R Z5686 u127 127)⟩,⟨(R u65 Z849 65),Z2194,Z3715,(R Z5867 u127 127)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z2635 u52 52),(R Z4863 u76 76),Z6428⟩,⟨(R u65 Z1692 65),(R u121 Z2957 121),Z5388,Z6841⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7708 u108 108),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1976,Z3498,(R Z5754 u112 112)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2248,Z3786,Z6062⟩,⟨(R (R Z1313 u30 30) u58 58),(R u116 (R u84 Z2712 84) 116),(R (R Z4893 u76 76) u127 127),(R Z6522 u111 111)⟩,⟨Z1759,(R u57 Z3029 57),Z5429,Z6889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7107,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1823,(R u126 Z3205 126),Z5500⟩,⟨⟨Z464,Z7802,Z464,Z464⟩,Z2055,Z3594,(R (R Z5801 u112 112) u127 127)⟩,⟨Z1076,(R (R Z2320 u46 46) u61 61),(R (R Z4748 u76 76) u78 78),(R Z6216 u75 75)⟩,⟨(R (R Z1419 u20 20) u32 32),Z2836,(R Z5052 u78 78),Z6636⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7392 u77 77) u108 108) u111 111),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1857,Z3319,(R Z5656 u112 112)⟩,⟨Z560,Z2140,Z3658,(R (R Z5842 u112 112) u127 127)⟩,⟨(R u7 Z1137 7),(R u121 Z2551 121),(R Z4838 u76 76),Z6362⟩,⟨(R (R Z1574 u15 15) u32 32),(R u57 Z2940 57),Z5324,Z6713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7594 u111 111),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1949 u46 46) u54 54),Z3386,Z5695⟩,⟨(R u84 Z894 84),Z2210,Z3729,(R Z5962 u75 75)⟩,⟨(R u57 Z1239 57),Z2658,(R Z4868 u76 76),Z6456⟩,⟨Z1723,(R u121 Z2962 121),(R Z5399 u112 112),(R (R Z6852 u95 95) u108 108)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7741,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1987 7),Z3505,(R Z5771 u112 112)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2252,Z3830,(R Z6090 u111 111)⟩,⟨Z1341,Z2761,(R Z4935 u78 78),Z6538⟩,⟨Z1764,(R u57 Z3034 57),(R Z5463 u127 127),Z6894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7136,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1831,(R u126 Z3209 126),Z5551⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z7824 u111 111),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3613,(R Z5815 u127 127)⟩,⟨Z1088,(R u126 Z2382 126),(R Z4782 u76 76),(R Z6244 u77 77)⟩,⟨(R u96 Z1433 96),(R (R (R Z2875 u87 87) u103 103) u127 127),Z5219,Z6652⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7534 u95 95),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1893,Z3352,Z5670⟩,⟨Z609,(R (R Z2162 u46 46) u58 58),Z3689,(R Z5848 u112 112)⟩,⟨(R u7 Z1145 7),(R (R Z2584 u52 52) u58 58),(R Z4846 u76 76),(R Z6392 u111 111)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R u57 Z2947 57),(R Z5362 u127 127),(R Z6754 u75 75)⟩⟩,⟨⟨⟨Z247,(R Z7614 u108 108),Z247,Z247⟩,Z1955,Z3415,(R Z5706 u127 127)⟩,⟨(R Z938 u20 20),(R (R Z2239 u75 75) u108 108),Z3763,(R Z5996 u95 95)⟩,⟨(R u121 Z1274 121),(R u116 (R u84 Z2699 84) 116),(R (R Z4875 u76 76) u127 127),Z6476⟩,⟨Z1734,(R u126 (R u121 Z2996 121) 126),(R Z5407 u127 127),Z6868⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7750 u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1995 7),Z3534,(R Z5778 u127 127)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2256,Z3859,Z6124⟩,⟨Z1358,Z2770,(R Z4964 u78 78),(R Z6560 u111 111)⟩,⟨Z1788,(R u121 Z3059 121),Z5479,Z6972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7031 u108 108) u111 111),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1815 u67 67),(R (R Z3120 u108 108) u128 128),(R Z5490 u112 112)⟩,⟨⟨Z440,(R (R Z7763 u108 108) u111 111),Z440,Z440⟩,Z2042,Z3564,Z5792⟩,⟨Z1046,Z2261,Z3881,(R Z6184 u75 75)⟩,⟨(R (R Z1392 u75 75) u95 95),(R u126 Z2812 126),(R Z5018 u78 78),(R Z6584 u95 95)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7217 u75 75),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1845,(R u64 (R u62 Z3265 62) 64),(R Z5570 u112 112)⟩,⟨(R Z519 u15 15),(R u121 Z2112 121),Z3642,(R (R Z5822 u112 112) u127 127)⟩,⟨Z1105,Z2413,(R Z4797 u76 76),(R Z6272 u77 77)⟩,⟨(R (R Z1472 u30 30) u61 61),Z2888,(R Z5296 u112 112),(R Z6674 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7578,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1921 u69 69) u103 103),Z3372,Z5678⟩,⟨(R u1 Z817 1),Z2187,Z3708,(R Z5859 u127 127)⟩,⟨(R Z1205 u20 20),Z2613,(R Z4859 u76 76),Z6412⟩,⟨(R u1 Z1666 1),(R u121 Z2954 121),Z5382,Z6811⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z7682 u108 108) u111 111),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,Z1965,Z3428,Z5741⟩,⟨(R (R Z969 u67 67) u87 87),Z2245,Z3782,Z6052⟩,⟨Z1302,(R u116 (R u84 Z2708 84) 116),(R (R (R Z4888 u76 76) u112 112) u127 127),(R Z6500 u95 95)⟩,⟨Z1749,(R u57 Z3020 57),Z5422,(R Z6885 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7083,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1819,(R u126 Z3197 126),Z5496⟩,⟨⟨Z459,(R (R Z7778 u95 95) u108 108),Z459,Z459⟩,Z2052,Z3570,(R Z5796 u112 112)⟩,⟨(R (R Z1073 u69 69) u87 87),Z2267,(R (R Z4741 u76 76) u78 78),(R Z6204 u75 75)⟩,⟨Z1398,Z2825,(R (R Z5040 u78 78) u112 112),Z6602⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7265 u75 75),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1851,(R u64 (R u62 Z3276 62) 64),Z5582⟩,⟨Z554,(R u121 Z2121 121),Z3649,(R Z5837 u127 127)⟩,⟨Z1128,(R u57 Z2512 57),(R (R Z4812 u76 76) u127 127),Z6352⟩,⟨(R u126 (R u96 Z1539 96) 126),(R u116 Z2916 116),(R Z5312 u127 127),(R (R Z6692 u108 108) u111 111)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7591,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1928,Z3380,(R Z5690 u112 112)⟩,⟨(R u65 Z856 65),Z2196,Z3716,(R Z5868 u127 127)⟩,⟨(R u84 Z1221 84),(R Z2637 u52 52),(R Z4865 u76 76),(R Z6440 u111 111)⟩,⟨(R u65 Z1698 65),(R u121 Z2959 121),(R Z5389 u127 127),(R Z6844 u108 108)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z7714 u108 108),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R u7 Z1981 7),Z3500,Z5756⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2249,Z3806,(R Z6068 u95 95)⟩,⟨(R (R Z1314 u30 30) u58 58),(R u116 Z2713 116),(R Z4896 u76 76),(R Z6524 u111 111)⟩,⟨Z1760,(R u57 Z3030 57),(R Z5430 u127 127),Z6890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7129,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1825,(R u126 Z3206 126),(R Z5505 u127 127)⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z7809 u111 111),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,(R (R Z2077 u103 103) u112 112),Z3606,Z5804⟩,⟨Z1077,(R Z2342 u111 111),(R (R Z4749 u76 76) u78 78),(R (R Z6224 u75 75) u111 111)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z2839,(R (R Z5056 u78 78) u127 127),(R Z6638 u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7491,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 Z1860 116),Z3325,Z5661⟩,⟨Z561,Z2151,Z3661,(R Z5844 u112 112)⟩,⟨(R u7 Z1139 7),Z2560,(R Z4839 u76 76),Z6364⟩,⟨(R (R Z1577 u15 15) u32 32),(R u57 Z2941 57),Z5325,(R Z6731 u75 75)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7596,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1950 u46 46) u54 54),Z3388,Z5696⟩,⟨(R u84 Z906 84),(R (R Z2236 u108 108) u111 111),Z3733,(R Z5968 u77 77)⟩,⟨(R u57 Z1242 57),(R u116 Z2693 116),(R (R Z4869 u76 76) u112 112),(R Z6460 u95 95)⟩,⟨Z1724,(R u121 Z2963 121),(R Z5400 u112 112),(R Z6860 u111 111)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7742,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1990 7),Z3517,(R Z5772 u112 112)⟩,⟨(R u84 Z1010 84),Z2253,Z3833,(R Z6092 u111 111)⟩,⟨Z1346,Z2766,(R Z4946 u78 78),Z6542⟩,⟨Z1765,(R u121 Z3047 121),Z5470,(R Z6897 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7148 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1833,(R (R u126 Z3210 126) u128 128),(R Z5558 u127 127)⟩,⟨⟨Z503,(R (R Z7827 u108 108) u111 111),Z503,Z503⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z3620,(R Z5816 u127 127)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u126 Z2391 126),(R Z4787 u76 76),(R Z6248 u77 77)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R (R Z2876 u87 87) u103 103) u127 127),Z5220,(R Z6658 u108 108)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7539,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1894,Z3353,(R Z5671 u127 127)⟩,⟨Z657,Z2171,Z3690,(R (R Z5849 u112 112) u127 127)⟩,⟨(R u7 Z1146 7),(R (R Z2585 u54 54) u58 58),(R Z4847 u76 76),Z6400⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5376,(R Z6757 u75 75)⟩⟩,⟨⟨⟨Z267,Z7633,Z267,Z267⟩,Z1957,Z3422,(R Z5707 u127 127)⟩,⟨(R Z940 u20 20),(R (R (R Z2240 u75 75) u108 108) u111 111),Z3775,(R Z6014 u108 108)⟩,⟨(R u121 Z1276 121),(R u116 (R u84 Z2701 84) 116),(R (R Z4876 u76 76) u112 112),(R Z6480 u108 108)⟩,⟨Z1737,(R u126 (R u121 Z2997 121) 126),Z5413,(R Z6875 u111 111)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7751 u111 111),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1996 7),Z3545,Z5781⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2257,Z3861,Z6130⟩,⟨(R (R Z1388 u75 75) u95 95),Z2771,(R (R Z4965 u78 78) u127 127),Z6566⟩,⟨Z1790,(R u121 Z3060 121),(R Z5480 u127 127),Z6993⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13333 ok13333)
