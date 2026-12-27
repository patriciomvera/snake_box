import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s42714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 90170691190816) (lf 57349)) (node (lf 15101075617) (lf 878297595318222876) (lf 15101075617) (lf 15101075617)) (node (lf 17248559295) (lf 1144046256076603504) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643271) (lf 9371972920119112007752) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3211535) (lf 129757137649734) (lf 1269899)) (node (lf 163831125205026) (lf 878307491728326696) (lf 163831125205026) (lf 163831125205026)) (node (lf 1728595) (lf 9150548914451132366872) (lf 1728595) (lf 1728595)) (node (lf 16040943843) (lf 129757271015475) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838659603) (lf 3391803) (lf 5838659603) (lf 5838659603)) (node (lf 12953460905) (lf 1116999922052169780) (lf 12953460905) (lf 12953460905)) (node (lf 66526426767385) (lf 9150620974244193681436) (lf 66526426767385) (lf 66526426767385)) (node (lf 958515) (lf 11007000612) (lf 958515) (lf 958515))) (node (node (lf 14832345243) (lf 3539315) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 963886877818667092) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 9298059825442386935848) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445854497302812360920) (lf 6051252713483388846100) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1335443) (lf 70926620958785) (lf 1062968270053376032) (lf 1335443)) (node (lf 15369314469) (lf 1026927927893983260) (lf 15369314469) (lf 15369314469)) (node (lf 827477) (lf 8264843990133075312664) (lf 827477) (lf 827477)) (node (lf 62129454243913) (lf 9372081019704308629600) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805698697) (lf 3162395) (lf 15973843054) (lf 10805698697)) (node (lf 15906152589) (lf 1116999921246863400) (lf 15906152589) (lf 15906152589)) (node (lf 121510599237781) (lf 8412426952121298173980) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856897071) (lf 8559955857719852957704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48930482233353) (lf 3162439) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363716796102272647188) (lf 1026927929907249210) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762026697) (lf 8412526032412612132894) (lf 136903762026697) (lf 136903762026697)) (node (lf 1859795) (lf 15973056622) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431771) (lf 3539325) (lf 52231030431771) (lf 52231030431771)) (node (lf 1532085) (lf 1008923973604081750) (lf 1532085) (lf 1532085)) (node (lf 12987084341976450662432) (lf 9150485876150976970798) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2072701) (lf 990885386442326036) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 141304224686305) (lf 990888686453653546) (lf 1543577607)) (node (lf 15503515783) (lf 878300893987373086) (lf 15503515783) (lf 15503515783)) (node (lf 4899528713) (lf 9297870665461944008728) (lf 4899528713) (lf 4899528713)) (node (lf 108807751456828358694338600) (lf 1152999578523328526) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 82814444134824463330082835) (lf 3178789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458762415) (lf 1008901983371526190) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610110882003) (lf 6862999529118679597084) (lf 122610110882003) (lf 122610110882003)) (node (lf 9372026984762366017710) (lf 122054918258696) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 119309428007061) (lf 3277145) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564857) (lf 1008911878976176192) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 9150485867354883948574) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 84671925010446) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 878297595049787416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 1035951068926492768) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 8412616119798322495546) (lf 1859683) (lf 1859683)) (node (lf 141304224653533) (lf 130851816718356) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9740205143286557491204) (lf 3260675) (lf 127555160834096) (lf 9740205143286557491204)) (node (lf 128104447402121) (lf 1035935127282958366) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695939) (lf 8264979098121896673304) (lf 1695939) (lf 1695939)) (node (lf 136904835899561) (lf 135804451422256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369155863667154990) (lf 878307492533633076) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 48934106603545) (lf 9371846795140289593372) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419363561) (lf 972858892768444436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6862900449933387776138) (lf 3457383) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639465) (lf 963880280748900424) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 6862999535715749363752) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 127552879132686) (lf 2023639) (lf 2023639))) (node (node (lf 10805829789) (lf 1026927927625547800) (lf 10805829789) (lf 10805829789)) (node (lf 12819325087) (lf 1135032459752079460) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644005) (lf 7822320312737077985344) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358985967) (lf 90170288537626) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1161947396767268868) (lf 70927023808577) (lf 96767761055776) (lf 1161947396767268868)) (node (lf 15235063971) (lf 878304192388087836) (lf 15235063971) (lf 15235063971)) (node (lf 12953460897) (lf 1144050654123114616) (lf 12953460897) (lf 12953460897)) (node (lf 131407143297191) (lf 9372081006510169096264) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3391763) (lf 127557845188696) (lf 1171471)) (node (lf 1450155) (lf 954870334661230632) (lf 1450155) (lf 1450155)) (node (lf 14698602707) (lf 9150593950447406153752) (lf 14698602707) (lf 14698602707)) (node (lf 16846250155) (lf 9396355080) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 3350935) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 1144021519816441908) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 6862945487022662680606) (lf 119311441764553) (lf 119311441764553)) (node (lf 811091) (lf 11812306992) (lf 811091) (lf 811091))) (node (node (lf 14832378013) (lf 3424633) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 1026937272601968724) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 9150593959243499175976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445854497302006923448) (lf 8191075026037589147668) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1409359877) (lf 141304359002353) (lf 8781541981979301953572) (lf 1409359877)) (node (lf 1368103) (lf 1080971123422527516) (lf 1368103) (lf 1368103)) (node (lf 56630687883271) (lf 9297861658262689251352) (lf 56630687883271) (lf 56630687883271)) (node (lf 57731273269289) (lf 666607519627640840) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11879424137) (lf 3293467) (lf 1153042465382465624) (lf 11879424137)) (node (lf 26941189349415) (lf 1144021519011135528) (lf 26941189349415) (lf 26941189349415)) (node (lf 990910679573217428) (lf 6641584557038233780252) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1648386740367253550) (lf 7305649318299359805448) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84628054252196339615170568) (lf 3293511) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16443154581) (lf 1080971125435793466) (lf 16443154581) (lf 16443154581)) (node (lf 123709622395033) (lf 7379535385880762466334) (lf 123709622395033) (lf 123709622395033)) (node (lf 8389599349) (lf 122060555780190) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326807) (lf 3441023) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980074653) (lf 1035945571368353878) (lf 16980074653) (lf 16980074653)) (node (lf 123710025212065) (lf 7822257255745224917044) (lf 123710025212065) (lf 123710025212065)) (node (lf 208915800236154) (lf 990888684977258516) (lf 208915800236154) (lf 208915800236154)))) (node (node (node (lf 9597689991) (lf 141303956119745) (lf 122057199960106) (lf 9597689991)) (node (lf 26940786647049) (lf 878307491057238046) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047159881) (lf 8412471985918548705304) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659657) (lf 120956212142100) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7748434236364146507923) (lf 3375401) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010555477762724118670) (lf 1035923581135798318) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 8412526031313100505116) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372022478413690945710) (lf 140746616209416) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 1035933476740448320) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 8265105202209998159902) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 9445426598155821203470) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793629) (lf 878304192119652376) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523358271) (lf 1117015862219309152) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 8486457139288823463994) (lf 15369789603) (lf 15369789603)) (node (lf 16980549869) (lf 8781623037976501747732) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10268778631) (lf 3449251) (lf 990910677089189936) (lf 10268778631)) (node (lf 128104984289417) (lf 1116999920575774750) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794243) (lf 9297996766251510611992) (lf 1794243) (lf 1794243)) (node (lf 132506789159081) (lf 16577708126) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136316053) (lf 3391797) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686383) (lf 954870335466537012) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882121) (lf 9298113862040845713436) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303419347121) (lf 792718206208180250) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8043618172539877081226) (lf 3309929) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543129) (lf 1026930675532202056) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 8486313014205142695976) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445950943288) (lf 8191327224318187470862) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123705863954585) (lf 1080971123154092056) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 1080990363735162982) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040484) (lf 9371954901322555981888) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358887615) (lf 9445498662346929029146) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597573) (lf 70926889590897) (lf 118757993938976) (lf 1597573)) (node (lf 1351717) (lf 900827138327379996) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 5829873772398985314328) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266164902) (lf 8412724221582542372950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 148437157003279) (lf 3277077) (lf 15571058792) (lf 148437157003279)) (node (lf 15906201741) (lf 1008913530189774888) (lf 15906201741) (lf 15906201741)) (node (lf 5973385299) (lf 9298275989428408090648) (lf 5973385299) (lf 5973385299)) (node (lf 16175177963) (lf 78074452492296) (lf 16175177963) (lf 16175177963))) (node (node (lf 14429642887) (lf 3473729) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 900827140340645946) (lf 1532083) (lf 1532083)) (node (lf 136904298930391) (lf 6641611579735509680158) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056437) (lf 1153018271026380848) (lf 2056437) (lf 2056437))) (node (node (lf 8117288054694580748428) (lf 3539321) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11585104751532957909034) (lf 1080980468130512980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 7822257252446690033710) (lf 1843297) (lf 1843297)) (node (lf 8523833403) (lf 90169885884436) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 172037) (lf 141304358969569) (lf 127554355527716) (lf 172037)) (node (lf 6912598055) (lf 1135014318951071772) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 6862900447727854010392) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 16577003528) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 87970460827784) (lf 3490077) (lf 129757272047710) (lf 87970460827784)) (node (lf 26941189316623) (lf 878304193596047406) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854716052) (lf 9150341751067296202780) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140203907735783) (lf 93467615510536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954929289) (lf 3539285) (lf 88520954929289) (lf 88520954929289)) (node (lf 417831) (lf 1135014320964337722) (lf 417831) (lf 417831)) (node (lf 8265118743802991411352) (lf 8486340030305348829214) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389566565) (lf 129757271392350) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 3309953) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581213) (lf 1117010364661170262) (lf 1581213) (lf 1581213)) (node (lf 141302345474265) (lf 8486340042399976734772) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224768221) (lf 108861583835156) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 10134610055) (lf 9482770506747171569856) (lf 1153042462295457834) (lf 10134610055)) (node (lf 89464347826477860678582308) (lf 954870333990141982) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107668906183) (lf 7896017195049270280216) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404841) (lf 792721498770374688) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801122323) (lf 3522857) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 1116988374428614702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571222) (lf 7379535384781250838556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926084153393) (lf 8560289124092278980616) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564823) (lf 1116998270033264704) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 8855446048566051340318) (lf 123709890928797) (lf 123709890928797)) (node (lf 9298276040562678857908) (lf 90169483231246) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 35736342732825) (lf 900827138058944536) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 1144037459983581280) (lf 4228243487) (lf 4228243487)) (node (lf 7047258211) (lf 8486511182484352008250) (lf 7047258211) (lf 7047258211)) (node (lf 2089087) (lf 1071977667526246420) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 122059079008326) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 1144021518340046878) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925259) (lf 9150485864056349065240) (lf 1925259) (lf 1925259)) (node (lf 8855486620552901755048) (lf 2023660) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7822122132367603810436) (lf 3522869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 1008913530995081268) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 9298122869240100470812) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085498367919587504) (lf 1044919785341386778) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279039888305635348) (lf 3375473) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120639513) (lf 1080973871060746312) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862875) (lf 8486340035802906968104) (lf 140202833862875) (lf 140202833862875)) (node (lf 141303956283625) (lf 9445777878926756741134) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106113677893785) (lf 1135014318682636312) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 1135033559263707238) (lf 70922862469153) (lf 70922862469153)) (node (lf 1892455) (lf 8855392028460266979400) (lf 1892455) (lf 1892455)) (node (lf 9445881521099734106334) (lf 108861986488346) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597575) (lf 70926889525313) (lf 15839002656) (lf 1597575)) (node (lf 10773348927598900822020) (lf 963877533110681628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1859779) (lf 6862891440528599253016) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 9298185957018279116896) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842271574514024582) (lf 3424537) (lf 15839510622) (lf 7600842271574514024582)) (node (lf 1941681) (lf 1035935127954047016) (lf 1941681) (lf 1941681)) (node (lf 12544308436063486623764) (lf 7379409283991684235292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980484325) (lf 7305577260705321746440) (lf 16980484325) (lf 16980484325))) (node (node (lf 48929945346057) (lf 3178821) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363446580124630417428) (lf 963877535123947578) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136903762043033) (lf 7379508364282998194206) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056439) (lf 1802380) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165839) (lf 3391869) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227823600260169882) (lf 1135023663659057236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010280481) (lf 9150422825756193669166) (lf 70925010280481) (lf 70925010280481)) (node (lf 17114816747) (lf 8560027921910960783380) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 141304358772929) (lf 8781623046772594769956) (lf 11074084997)) (node (lf 11342766215) (lf 878294296917508126) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 8264852997332330070040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1466508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96767761809544) (lf 3490079) (lf 1153049062720667752) (lf 96767761809544)) (node (lf 61026049810447) (lf 900827139535339566) (lf 61026049810447) (lf 61026049810447)) (node (lf 103367511432038939215151174) (lf 7895990175650529263644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 131407411994799) (lf 8191246156226359771144) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349909) (lf 3473751) (lf 101715631349909) (lf 101715631349909)) (node (lf 319511) (lf 954868683447631936) (lf 319511) (lf 319511)) (node (lf 9150593986187708924056) (lf 7822284265248361283614) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 7852564533) (lf 5903624714399380570126) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 878288798956634136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2072757) (lf 1144031962425442390) (lf 2072757) (lf 2072757)) (node (lf 1013431976714764448) (lf 9298167918430513791028) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599005) (lf 8781541973183208931348) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 8560181059691454447664) (lf 13356032135)) (node (lf 92919941079177) (lf 1008913529518686238) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557845983430) (lf 9297969744653746339864) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803301) (lf 12013830180) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801155093) (lf 3260715) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 1144021519413788718) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 8412553052910864777244) (lf 1777753) (lf 1777753)) (node (lf 1657395039200673840) (lf 693635715870965780) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 32437539397651) (lf 3457381) (lf 32437539397651) (lf 32437539397651)) (node (lf 2023575) (lf 1144019867797536832) (lf 2023575) (lf 2023575)) (node (lf 1008927827197329564) (lf 9150611968144450551838) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 974935) (lf 8560181040999756775438) (lf 974935) (lf 974935))) (node (node (lf 10625756950164884652056) (lf 963877532842246168) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 1080989264223535204) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425509) (lf 9298185936127558189114) (lf 128108474425509) (lf 128108474425509)) (node (lf 115457138711704186634747998) (lf 6493974574551758274586) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110512261243017) (lf 3260681) (lf 990910678565584966) (lf 110512261243017)) (node (lf 1400875) (lf 878300894658461736) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 9150539907251877609496) (lf 13893165199) (lf 13893165199)) (node (lf 16040960235) (lf 1044953867785797683) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 3473719) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686377) (lf 1035935128759353396) (lf 16174686377) (lf 16174686377)) (node (lf 66526426865689) (lf 9298167905236374257692) (lf 66526426865689) (lf 66526426865689)) (node (lf 974965) (lf 972865489838211104) (lf 974965) (lf 974965))) (node (node (lf 86322065875085) (lf 3539313) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 1135017066589290568) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 8265042157312772997160) (lf 140202833862815) (lf 140202833862815)) (node (lf 141303956185305) (lf 990876590349172756) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 123708011454621) (lf 878288799225069596) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806492703664705503264) (lf 1117024658312331376) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 108203214782563847118798886) (lf 9371909869724328706120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9408965512754617893054) (lf 15838953498) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 286725) (lf 70927023841345) (lf 93469226123296) (lf 286725)) (node (lf 8265006124671624773784) (lf 810733704162213916) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 1144046259834699888) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 9371981927318366765128) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 3244303) (lf 8560289158177139441734) (lf 1400971)) (node (lf 11745452195) (lf 900812293779554344) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 9298122867041077215256) (lf 5839167571) (lf 5839167571)) (node (lf 16846282987) (lf 129757271711838) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838725143) (lf 3440955) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607913) (lf 1135006071473012788) (lf 132504104607913) (lf 132504104607913)) (node (lf 103971162662587912732344344) (lf 9298194926834138529820) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007715) (lf 120957286055972) (lf 1007715) (lf 1007715))) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 963886881576763476) (lf 16711622825) (lf 16711622825)) (node (lf 140202699514015) (lf 9371846801737359360040) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445854497302812360888) (lf 6493974571253223391252) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597587) (lf 70926084087873) (lf 999920074293493792) (lf 1597587)) (node (lf 125906229469349) (lf 1035913685531148316) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221260487163908) (lf 8412417942723020161048) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 62129454243881) (lf 9298276031209849946212) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879440521) (lf 3195163) (lf 17181802624) (lf 11879440521)) (node (lf 1941645) (lf 1134999474403246120) (lf 1941645) (lf 1941645)) (node (lf 134704738771093) (lf 8486213928416270598172) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826572574767) (lf 5903651732698609958920) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84626873552489231146975240) (lf 3211591) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416622741) (lf 1035930178205564986) (lf 12416622741) (lf 12416622741)) (node (lf 119311307448473) (lf 8486313008707584557086) (lf 119311307448473) (lf 119311307448473)) (node (lf 1728691) (lf 17181016192) (lf 1728691) (lf 1728691))) (node (node (lf 86440483642843358226989070) (lf 3359103) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980074677) (lf 1008923977362178134) (lf 16980074677) (lf 16980074677)) (node (lf 1585337444088872992) (lf 9371846805035894243374) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 1711438235534573684) (lf 8560054943508725055508) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 2617319431) (lf 141304224555201) (lf 990900781081739306) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 837756401438113822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 6862945483724127797272) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205353373736) (lf 792714906264010772) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971407) (lf 1008913530592428078) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 7822230220953321111580) (lf 119311441748167) (lf 119311441748167)) (node (lf 8855513644349823500462) (lf 127552476479496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307817394313) (lf 3162463) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515687) (lf 1008913531800387648) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 9298059819944828796958) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 7969687072256372719630) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 810731505138958360) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 1035951072684589152) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8486403096093294919738) (lf 6913040483) (lf 6913040483)) (node (lf 17249050861) (lf 140747421515796) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 9740205152082650513412) (lf 3293443) (lf 15839133744) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 1080950781316562974) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 8412553050711841521688) (lf 1794255) (lf 1794255)) (node (lf 128108474212521) (lf 13289021510) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369155863667154984) (lf 900818890849321012) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53332287348809) (lf 7896161312436369653788) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192074417) (lf 120956212314132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8043492070650799079562) (lf 3539303) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639449) (lf 963880284506996808) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 7084360464600666636328) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 15838855182) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954589) (lf 1035911486507892760) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 1135032463510175844) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 9371846814931498893376) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358985951) (lf 93468823470106) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1138821) (lf 70927023743073) (lf 9445525687243228184608) (lf 1138821)) (node (lf 11476983971) (lf 864776899690758172) (lf 11476983971) (lf 11476983971)) (node (lf 17248559281) (lf 1144050657881211000) (lf 17248559281) (lf 17248559281)) (node (lf 9076870068535266394310) (lf 8265105231896812109908) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 25840603750407) (lf 3178773) (lf 15839461464) (lf 25840603750407)) (node (lf 15906250923) (lf 963862688562855976) (lf 15906250923) (lf 15906250923)) (node (lf 14430134419) (lf 9298167903037351002136) (lf 14430134419) (lf 14430134419)) (node (lf 9224444023324234498218) (lf 120955675410440) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14429659287) (lf 3375425) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 864793392365174842) (lf 434227) (lf 434227)) (node (lf 136903762043093) (lf 7379454321087469649950) (lf 136903762043093) (lf 136903762043093)) (node (lf 679987) (lf 120958091362352) (lf 679987) (lf 679987))) (node (node (lf 121506572181645) (lf 3449251) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576050203) (lf 1026937276360065108) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161129118) (lf 8855464068462118993960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2056315) (lf 8560009907512451268628) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 141304359002337) (lf 118758262374436) (lf 2483101701)) (node (lf 3154452519) (lf 1116978478823964700) (lf 3154452519) (lf 3154452519)) (node (lf 1468229559387750471) (lf 6198817661073102192664) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 66528037642341) (lf 806234502379896840) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879587981) (lf 3375389) (lf 1062971572346404952) (lf 11879587981)) (node (lf 34637904994347) (lf 810743599766863918) (lf 34637904994347) (lf 34637904994347)) (node (lf 9003002018649834406036) (lf 6862945485923151052828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192090855) (lf 90169080578056) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84628054252200188107210760) (lf 3342663) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9002839869819446395028) (lf 1116994971498381370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 7822257243650597011486) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131109) (lf 127558113919080) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 3473791) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581237) (lf 1035945575126450262) (lf 1581237) (lf 1581237)) (node (lf 141302345490649) (lf 7896044232040197341236) (lf 141302345490649) (lf 141302345490649)) (node (lf 208915598884980) (lf 1062946279015186452) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 10134560903) (lf 141303419248833) (lf 15839084586) (lf 10134560903)) (node (lf 57727649128485) (lf 900806796221415454) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286921) (lf 6862972505321892069400) (lf 5973286921) (lf 5973286921)) (node (lf 128108608659625) (lf 1044916485397217300) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1220629) (lf 3408169) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 1035935128356700206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 8486313007608072929308) (lf 122609976631495) (lf 122609976631495)) (node (lf 1974385) (lf 990910674404835336) (lf 1974385) (lf 1974385))) (node (node (lf 7969714099905612644488) (lf 3375457) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466535) (lf 1035935129564659776) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 9298122870339612098590) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547861) (lf 87970459942926) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 864774700667502616) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 1117015865977405536) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 8265105217603160948794) (lf 15504007331) (lf 15504007331)) (node (lf 16980549853) (lf 999920073488187412) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 8781695110963702595632) (lf 92919001325703)) (node (lf 128105521160329) (lf 1134993976845107230) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 7822320290746845429784) (lf 1925315) (lf 1925315)) (node (lf 136904835670185) (lf 15570722920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 963869285632622644) (lf 106114751783081) (lf 106114751783081)) (node (lf 48934106505241) (lf 8265105201110486532124) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419314353) (lf 10335911962) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 1026930679290298440) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145255452758) (lf 7896044225443127574568) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 113643749955258445950812216) (lf 1062968268845416462) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12953329823) (lf 1116976279800709144) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 1080990367493259366) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 9298276011418640646208) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304358756543) (lf 96767358402586) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1138823) (lf 70926889590881) (lf 14765260832) (lf 1138823)) (node (lf 55528894308389) (lf 954848892238331932) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933327044768) (lf 6198808653873847435288) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 9150593984532266614870) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1215997190170861574) (lf 3293461) (lf 1933532) (lf 1215997190170861574)) (node (lf 1450149) (lf 1026913083346157608) (lf 1450149) (lf 1450149)) (node (lf 7852466261) (lf 6420178592157042720796) (lf 7852466261) (lf 7852466261)) (node (lf 139104396091621) (lf 8559928836122088685576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7895918115861830975622) (lf 3506497) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 954865384912748602) (lf 1466531) (lf 1466531)) (node (lf 123709622509721) (lf 7895990176750040891422) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007267) (lf 13288702022) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 1080980471888609364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329689) (lf 8264979110216524578862) (lf 70925010329689) (lf 70925010329689)) (node (lf 17114833147) (lf 7969732111551181389844) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 303109) (lf 141304358969537) (lf 15839035428) (lf 303109)) (node (lf 6912532487) (lf 1144000076588236828) (lf 6912532487) (lf 6912532487)) (node (lf 8486466157489772093634) (lf 7379409281792660979736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738601) (lf 98416223944724) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96766553849992) (lf 3359007) (lf 1071978771869712478) (lf 96766553849992)) (node (lf 61026184060967) (lf 864786795295408174) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 6641611578635998052380) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 96766150443016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307817394327) (lf 3359063) (lf 119307817394327) (lf 119307817394327)) (node (lf 417815) (lf 1144021520219095098) (lf 417815) (lf 417815)) (node (lf 9150593986187843240088) (lf 9150422816960100646942) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389566549) (lf 129757942481000) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 702645114081869848) (lf 122606218043535) (lf 122606218043535)) (node (lf 2072769) (lf 1117010368419266646) (lf 2072769) (lf 2072769)) (node (lf 123709890961569) (lf 9150422829054728552500) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050875) (lf 7969885233938512265236) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 11208351879) (lf 9482770506746634698944) (lf 9445777894319919530026) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 963857191004717086) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 119310502125705) (lf 8264952076524132401176) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915977) (lf 12013797408) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 1116999921649516590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 7822257242551085383708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1657395039200723048) (lf 792711609138413582) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7969822190145161560200) (lf 3539297) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2023615) (lf 1116999922857476160) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 9150593953745941037086) (lf 139103322218653) (lf 139103322218653)) (node (lf 991351) (lf 93468018163726) (lf 991351) (lf 991351))) (node (node (lf 53328528777241) (lf 954846693215076376) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 1144037463741677664) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 9150593969139103825978) (lf 7047258149) (lf 7047258149)) (node (lf 70927023726687) (lf 8560289130689348747284) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11342651529) (lf 3178761) (lf 127556637229126) (lf 11342651529)) (node (lf 8560118005452542083208) (lf 783718703467708456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1053962173398139018) (lf 9371846792941266337816) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 9150634525732254580904) (lf 15972810803) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957885309074) (lf 3359031) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607919) (lf 1026919680415924276) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 8412724189696705167388) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153054011731837104) (lf 792721504743063584) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 156132798865434) (lf 3441009) (lf 156132798865434) (lf 156132798865434)) (node (lf 12953526453) (lf 1080973874818842696) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 9297996775047603634216) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956283609) (lf 5903651739295679725588) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 123705863938201) (lf 1143997877564981272) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806208975238511067168) (lf 1135033563021803622) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 57731273482279) (lf 9371900862525073948744) (lf 57731273482279) (lf 57731273482279)) (node (lf 9445881521099734106302) (lf 8560181047596826542106) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204363) (lf 70926889394241) (lf 130852622024736) (lf 1204363)) (node (lf 11342749859) (lf 1008892087766876188) (lf 11342749859) (lf 11342749859)) (node (lf 696393) (lf 7379400274593406222360) (lf 696393) (lf 696393)) (node (lf 57731273498697) (lf 9150621011627589025888) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722761) (lf 3473689) (lf 130856782774366) (lf 9597722761)) (node (lf 15906250893) (lf 1080956278874701864) (lf 15906250893) (lf 15906250893)) (node (lf 121510599237843) (lf 7822131141761518780444) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135039063399416036) (lf 7969660047360073564168) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143619751945) (lf 3195205) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363716797751741530148) (lf 1008908580441292858) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622493385) (lf 7822230222052832739358) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023635) (lf 14899314782) (lf 2023635) (lf 2023635))) (node (node (lf 17044242358287) (lf 3416479) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953542837) (lf 1135023667417153620) (lf 12953542837) (lf 12953542837)) (node (lf 1585337444088922200) (lf 7822320302841473335342) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 17114816731) (lf 1062939681945321492) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10000375941) (lf 141304224751857) (lf 1044956070835716132) (lf 10000375941)) (node (lf 15503532199) (lf 783713205909569566) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 8412426949922274918424) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 2023564) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1204243) (lf 3178785) (lf 1071986469256413288) (lf 1204243)) (node (lf 61026049777679) (lf 954858787842981934) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 8264925057125391384604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 8560181037701221892104) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307817394325) (lf 3490135) (lf 119307817394325) (lf 119307817394325)) (node (lf 974871) (lf 954870336271843392) (lf 974871) (lf 974871)) (node (lf 14967087323) (lf 8265006123018195828766) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 990873291411587086) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104918) (lf 756688309610414104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980025501) (lf 1144031966183538774) (lf 16980025501) (lf 16980025501)) (node (lf 1153045214564941984) (lf 9150620987438333214772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719085) (lf 118757188632596) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122313) (lf 3195139) (lf 118759067680816) (lf 1122313)) (node (lf 128104447402149) (lf 1026907585788018718) (lf 128104447402149) (lf 128104447402149)) (node (lf 118760746303624) (lf 7379535382582227583000) (lf 118760746303624) (lf 118760746303624)) (node (lf 132506789388489) (lf 12013879338) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801187861) (lf 3309867) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 837768496066019380) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348821) (lf 8486340029205837201436) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107241) (lf 720657313635237908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673615379) (lf 3359079) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653869361316282518) (lf 1144021520621748288) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520860) (lf 9150620975343705309214) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2040055) (lf 118756785979406) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516225564) (lf 1008889888743620632) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 1080989267981631588) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 9150620990736868098106) (lf 130307497681061) (lf 130307497681061)) (node (lf 115457138711704186634747966) (lf 87971265249306) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 7379454317793297612932) (lf 3293449) (lf 8560262136579375169606) (lf 7379454317793297612932)) (node (lf 32438747488291) (lf 837761898996252712) (lf 32438747488291) (lf 32438747488291)) (node (lf 16040845519) (lf 9298113859841822457880) (lf 16040845519) (lf 16040845519)) (node (lf 15906726115) (lf 127558113624115) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237015) (lf 3506487) (lf 1237015) (lf 1237015)) (node (lf 1581233) (lf 1080962875944468532) (lf 1581233) (lf 1581233)) (node (lf 66526963769417) (lf 8486529180390187106332) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007733) (lf 120957017620512) (lf 1007733) (lf 1007733))) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (node (lf 12953526441) (lf 1135017070347386952) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 8412616109902717845544) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956185273) (lf 8559982885914686996500) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12953329817) (lf 756690508633669660) (lf 12953329817) (lf 12953329817)) (node (lf 96718788228421268019740704) (lf 1117024662070427760) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214755541699262988326) (lf 9150593976835685220424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 2105473) (lf 990910675612794906) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155655) (lf 70927023808625) (lf 8781415878990712094752) (lf 155655)) (node (lf 2885984291) (lf 878300893853155356) (lf 2885984291) (lf 2885984291)) (node (lf 12953526433) (lf 1135043454868357240) (lf 12953526433) (lf 12953526433)) (node (lf 131407277777063) (lf 9372026963314640552008) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155205) (lf 3260687) (lf 14765719640) (lf 1155205)) (node (lf 12550791339) (lf 900827139132686376) (lf 12550791339) (lf 12550791339)) (node (lf 14430150867) (lf 8412724187497681911832) (lf 14430150867) (lf 14430150867)) (node (lf 16040943787) (lf 666609719791747080) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893331) (lf 3473723) (lf 10268893331) (lf 10268893331)) (node (lf 16174686377) (lf 1135014320561684532) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297449857048) (lf 9298275991627431346204) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007699) (lf 11409653802) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682645) (lf 3375481) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 1008922874092453972) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 8265105207707556298792) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445854497302812229816) (lf 87970862596116) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597603) (lf 116061638510497148122693696) (lf 1062977066146529312) (lf 1597603)) (node (lf 15369412773) (lf 1035935127148740636) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 8486204919017992585240) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 9372081032898448162936) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879587983) (lf 3244315) (lf 1044956074325377112) (lf 11879587983)) (node (lf 1062946280492531852) (lf 1135014319756378152) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 134705007206549) (lf 9297870667660967264284) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438291503) (lf 8559982879317617229832) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84628054144109948558278664) (lf 3227975) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12148056213) (lf 1035935129162006586) (lf 12148056213) (lf 12148056213)) (node (lf 136903762026649) (lf 9150395795362336374814) (lf 136903762026649) (lf 136903762026649)) (node (lf 9224480056518695862450) (lf 120960775716952) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1532061) (lf 1026938372113596502) (lf 1532061) (lf 1532061)) (node (lf 123710025212121) (lf 8486511175887282241582) (lf 123710025212121) (lf 123710025212121)) (node (lf 1711438235534573684) (lf 9445498659048394145812) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 4764803079) (lf 141303956250849) (lf 118758665027626) (lf 4764803079)) (node (lf 1384489) (lf 878304192522305566) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 7379454317788934766616) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404901) (lf 12013699092) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 131403384938639) (lf 1026916381881040942) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 7896017197248293535772) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372026984762365821102) (lf 15838806024) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119309428072601) (lf 3211615) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515671) (lf 1026926277485690944) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 9371846796239801221150) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 990876589946519566) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 878300893584719896) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 1080987065200279648) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 9371846811632964010042) (lf 15504023779) (lf 15504023779)) (node (lf 17249050845) (lf 990910675210141716) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 9740205152083657170950) (lf 3318163) (lf 130853695766576) (lf 9740205152083657170950)) (node (lf 128104447385737) (lf 1080971123556745246) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925327) (lf 8486340027006813945880) (lf 1925327) (lf 1925327)) (node (lf 136905372803273) (lf 16577511494) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117108525703317) (lf 3244337) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 900827139937992756) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 8265096193911231774748) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419363505) (lf 999880490532716564) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8043618172539944263818) (lf 3178857) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639541) (lf 1008916277022687304) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 7379508369780556333096) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926621024345) (lf 140747018862606) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10805829785) (lf 1035935126880305176) (lf 10805829785) (lf 10805829785)) (node (lf 12819226783) (lf 1144039659006836836) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611234) (lf 9150593972437638709312) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358985919) (lf 990885386844979226) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1204357) (lf 70927023743041) (lf 108862389141536) (lf 1204357)) (node (lf 15235113123) (lf 878307490923020316) (lf 15235113123) (lf 15235113123)) (node (lf 17248559265) (lf 1144052853146370172) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266394278) (lf 9150548947436481200212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 148436083138566) (lf 3195157) (lf 130856380121176) (lf 148436083138566)) (node (lf 1400973) (lf 963877533915988008) (lf 1400973) (lf 1400973)) (node (lf 8043744303020015894674) (lf 9371954879332323426328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057873125) (lf 1044912088491556872) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429642899) (lf 3408193) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 878307492936286266) (lf 483379) (lf 483379)) (node (lf 119311441764505) (lf 8264898036627138740254) (lf 119311441764505) (lf 119311441764505)) (node (lf 111830139851395718072385586) (lf 999895883695505456) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832345237) (lf 3473785) (lf 14832345237) (lf 14832345237)) (node (lf 67623924883483) (lf 1035944471856726100) (lf 67623924883483) (lf 67623924883483)) (node (lf 9371954918370892693662) (lf 6862999539014284247086) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8523849851) (lf 1062937482922033172) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 73733) (lf 141304359002305) (lf 14765293604) (lf 73733)) (node (lf 6912548903) (lf 1116999920441557020) (lf 6912548903) (lf 6912548903)) (node (lf 1468220762355195910) (lf 6420178589958019465240) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129454227529) (lf 891787497708085256) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879587977) (lf 3391773) (lf 1062977069904625752) (lf 11879587977)) (node (lf 26941189349391) (lf 878300895061114926) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098997070630109332) (lf 8264898035527627112476) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140203907735787) (lf 7969732104954111623176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84628054252200188107194376) (lf 3391829) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 1116999922454822970) (lf 516153) (lf 516153)) (node (lf 136903761928345) (lf 8264979101420431556638) (lf 136903761928345) (lf 136903761928345)) (node (lf 8121131093) (lf 15839494284) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326799) (lf 3506559) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953493661) (lf 1080981567642140758) (lf 12953493661) (lf 12953493661)) (node (lf 123710025179297) (lf 8264979113515059462196) (lf 123710025179297) (lf 123710025179297)) (node (lf 208915800236148) (lf 8781442893991406600212) (lf 208915800236148) (lf 208915800236148)))) (node (node (node (lf 11208302727) (lf 9482770506747171700960) (lf 130853293113386) (lf 11208302727)) (node (lf 57727112224777) (lf 900827138461597726) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 9297942723055982067736) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803303) (lf 12013748250) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944596496403) (lf 3424553) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781442908838841073806) (lf 1080959577409585198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 9150395794262824747036) (lf 122609976631447) (lf 122609976631447)) (node (lf 62129856913457) (lf 1044956068956667912) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466519) (lf 1080969473014235200) (lf 1466519) (lf 1466519)) (node (lf 123709890977949) (lf 8412724190796216795166) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443547829) (lf 7969714093854136991758) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 878307490654584856) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 1135030260728823904) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 8486466146488078221370) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 16980484317) (lf 1044956069761974292) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10268778629) (lf 3514795) (lf 118760544075846) (lf 10268778629)) (node (lf 6789194545579406164104) (lf 1135014319085289502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925339) (lf 7896107267041817853976) (lf 1925339) (lf 1925339)) (node (lf 9150666052579048063176) (lf 16577790056) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136283269) (lf 3473717) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702697) (lf 963877534721294388) (lf 11879702697) (lf 11879702697)) (node (lf 66526426882073) (lf 8486466129995403804700) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153054011731837160) (lf 972862191303327770) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 18143888236565) (lf 3309935) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 1035937874786959432) (lf 3825541145) (lf 3825541145)) (node (lf 1576312652513853470) (lf 8264979106917989695528) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 113643491687329514818043960) (lf 129757137190926) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813471) (lf 1116999920173121560) (lf 15100813471) (lf 15100813471)) (node (lf 35738356162593) (lf 1117019160754192486) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 9372062987713613070400) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 140204578824415) (lf 990888685379911706) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204359) (lf 70926889590849) (lf 122056528871456) (lf 1204359)) (node (lf 10773132748219717271556) (lf 954870333855924252) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630403) (lf 6420169582758764707864) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 9150621006130030886998) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 3375385) (lf 15973711982) (lf 11745353871)) (node (lf 15906250917) (lf 1026927928699289640) (lf 15906250917) (lf 15906250917)) (node (lf 5973385237) (lf 6641539521041959993372) (lf 5973385237) (lf 5973385237)) (node (lf 16175177957) (lf 5682263782215928414216) (lf 16175177957) (lf 16175177957))) (node (node (lf 1253401) (lf 3522881) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 954870335869190202) (lf 1466515) (lf 1466515)) (node (lf 136903762043081) (lf 8264925058224903012382) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007251) (lf 120959567757382) (lf 2007251) (lf 2007251))) (node (node (lf 18144022454287) (lf 3219847) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325083) (lf 1117009265149542484) (lf 12819325083) (lf 12819325083)) (node (lf 53332690018337) (lf 8412553062806469427246) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980599019) (lf 990882087907393556) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 141304358904033) (lf 130852890460196) (lf 9463472261)) (node (lf 11342766243) (lf 1144021518205829148) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 7822131139562495524888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139051561) (lf 135799619289108) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 96767761825932) (lf 3408159) (lf 129757943136360) (lf 96767761825932)) (node (lf 61026184060943) (lf 878307492130979886) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232775721031) (lf 6862972507520915324956) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203907735759) (lf 108860778528776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119307280507017) (lf 3408215) (lf 119307280507017) (lf 119307280507017)) (node (lf 516135) (lf 900825487919087680) (lf 516135) (lf 516135)) (node (lf 9150562459341049888920) (lf 9297996769550045495326) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8389566517) (lf 140753327194240) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 878287699444989976) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980123805) (lf 1135024763170685014) (lf 16980123805) (lf 16980123805)) (node (lf 141302345474209) (lf 9297996781644673400884) (lf 141302345474209) (lf 141302345474209)) (node (lf 139105067180253) (lf 990900779605344276) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355835527) (lf 9482770504547611443392) (lf 108863462883376) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 963877533244899358) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 8486313005409049673752) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 1112511164489383968) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46731190542357) (lf 3195179) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 1135002772938129454) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 7896044218846057807900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577380161132323209264) (lf 9530605582) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 1135012668542779456) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 9298167906335885885470) (lf 139103053717661) (lf 139103053717661)) (node (lf 1040503) (lf 96766553096206) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293661) (lf 954870333587488792) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341855) (lf 1035953267949748324) (lf 8523341855) (lf 8523341855)) (node (lf 13134604255219359170596) (lf 9298167921729048674362) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023726655) (lf 1062977065341222932) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 13490135177) (lf 3211529) (lf 15839313990) (lf 13490135177)) (node (lf 8560118009301034123400) (lf 878297596123529256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972615) (lf 7896161310237346398232) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052579047833768) (lf 120960776036440) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7822230218758660702340) (lf 3408183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 1026927929504596020) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865737) (lf 8486511165991677591580) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153054011731804336) (lf 891800696545394720) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 156132798865428) (lf 3457393) (lf 156132798865428) (lf 156132798865428)) (node (lf 12416622761) (lf 1117002668079775816) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 7379562412976084877352) (lf 123710025162911) (lf 123710025162911)) (node (lf 136905641238745) (lf 6272586620770541846548) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12953329821) (lf 1144021517937393688) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705568816) (lf 1144040758518464614) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 61029942616135) (lf 8265105225299742343240) (lf 61029942616135) (lf 61029942616135)) (node (lf 9445881521099733975230) (lf 14765211674) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335435) (lf 70926621089889) (lf 990910676015448096) (lf 1335435)) (node (lf 12148088997) (lf 1008913529384468508) (lf 12148088997) (lf 12148088997)) (node (lf 827465) (lf 7822122132363240767512) (lf 827465) (lf 827465)) (node (lf 57731273498665) (lf 9298276029010826690656) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805698701) (lf 3490073) (lf 140752387571806) (lf 10805698701)) (node (lf 1351821) (lf 1080971124227833896) (lf 1351821) (lf 1351821)) (node (lf 121510330785941) (lf 7895918118056491204636) (lf 121510330785941) (lf 121510330785941)) (node (lf 1957999) (lf 990873291008933896) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233365) (lf 3227973) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363716797751741530132) (lf 1008913531397734458) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136904298930389) (lf 7896017198347805163550) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056419) (lf 15570403432) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915351) (lf 3441021) (lf 52228882915351) (lf 52228882915351)) (node (lf 1581243) (lf 1144030862913814612) (lf 1581243) (lf 1581243)) (node (lf 1585320401457315872) (lf 8412616113201252728878) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17114816699) (lf 8781388850795878055956) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074183301) (lf 141304224751841) (lf 8781650068370359042084) (lf 11074183301)) (node (lf 15503515811) (lf 878297595452440606) (lf 15503515811) (lf 15503515811)) (node (lf 5973286983) (lf 8486213926217247342616) (lf 5973286983) (lf 5973286983)) (node (lf 66527500509225) (lf 720654009127665678) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 3211553) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 954870335063883822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511405016791359471638) (lf 8486285986010308657180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203773452463) (lf 118756383326216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 3539287) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 963875882702389312) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 7896107270340352737310) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 8559955861018387841038) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 878294296514854936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2072733) (lf 1026943869671735392) (lf 2072733) (lf 2072733)) (node (lf 1153045214564909216) (lf 9298276004821570879540) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304224719069) (lf 14765162516) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 14765391920) (lf 40134926082057)) (node (lf 97318121824393) (lf 1026927928028200990) (lf 97318121824393) (lf 97318121824393)) (node (lf 127556839325832) (lf 7822257240352062128152) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789388457) (lf 16577282090) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83418980732527781374738436) (lf 3326251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 878304193998700596) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106603593) (lf 9150422815860589019164) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419363565) (lf 792714907673296916) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1270031589472165906) (lf 3408231) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1515577) (lf 954873081494143048) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 9298275992726942973982) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089207) (lf 14765113358) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225560) (lf 1008913529116033048) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 1117018061242564708) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 9298194943326812946490) (lf 134706081112293) (lf 134706081112293)) (node (lf 115457138711704186634616894) (lf 7969714100451206758426) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1155211) (lf 3326217) (lf 8781623065464292442182) (lf 1155211)) (node (lf 163830319898658) (lf 878304193193394216) (lf 163830319898658) (lf 163830319898658)) (node (lf 14966972559) (lf 9371900836136794882072) (lf 14966972559) (lf 14966972559)) (node (lf 16846266603) (lf 15839494195) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3522871) (lf 2080579607) (lf 2080579607)) (node (lf 16174817457) (lf 1080971125033140276) (lf 16174817457) (lf 16174817457)) (node (lf 53332287234073) (lf 9150611967044938924060) (lf 53332287234073) (lf 53332287234073)) (node (lf 958563) (lf 1044923083876270112) (lf 958563) (lf 958563))) (node (node (lf 121506572230805) (lf 3391859) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 1144024265844047944) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 8855337967672552390696) (lf 140202699612319) (lf 140202699612319)) (node (lf 141303956054201) (lf 8781343814799604269076) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15100813465) (lf 878294296783290396) (lf 15100813465) (lf 15100813465)) (node (lf 11806492703664302850080) (lf 1135039056821846128) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 108203214782563847118569510) (lf 9371954905720602493000) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70927023841401) (lf 8191327230915257237530) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 286727) (lf 70927023808609) (lf 9445498665645463912480) (lf 286727)) (node (lf 11208532131) (lf 837755301926486044) (lf 11208532131) (lf 11208532131)) (node (lf 17248559289) (lf 1135043458626453624) (lf 17248559289) (lf 17248559289)) (node (lf 131407143526599) (lf 9372062992111659581512) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1286285) (lf 3326223) (lf 122060286967896) (lf 1286285)) (node (lf 8633913991695749628042) (lf 954855489308098600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916691) (lf 8486511163792654336024) (lf 14295916691) (lf 14295916691)) (node (lf 15772442795) (lf 693631317556019208) (lf 15772442795) (lf 15772442795))) (node (node (lf 10671562903) (lf 3506491) (lf 10671562903) (lf 10671562903)) (node (lf 16174817457) (lf 1144013270727770164) (lf 16174817457) (lf 16174817457)) (node (lf 123709622509781) (lf 6641584558137745408030) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007667) (lf 1153014972491497514) (lf 1007667) (lf 1007667))) (node (node (lf 121506840682637) (lf 3408249) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 1008922877850550356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265145767599913156766) (lf 8486511172588747358248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9187586568371679461560) (lf 990879888884105236) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7158066364012550996100) (lf 141304359002361) (lf 96768029491236) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1080949681804935196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 9150287705672744402968) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 1466487) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805682313) (lf 3277083) (lf 129757137797208) (lf 10805682313)) (node (lf 1433647) (lf 1144006673658003496) (lf 1433647) (lf 1433647)) (node (lf 1098999269854716114) (lf 6420223628153316507676) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1648379043718676526) (lf 990879888078798856) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 84628054252200188107210772) (lf 3260743) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16443154597) (lf 1080966174479351866) (lf 16443154597) (lf 16443154597)) (node (lf 136904298930377) (lf 9297969747952281223198) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007157) (lf 999917873928061016) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550765582) (lf 3408255) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2072763) (lf 1026938375871692886) (lf 2072763) (lf 2072763)) (node (lf 141302345490653) (lf 7379535397975390371892) (lf 141302345490653) (lf 141302345490653)) (node (lf 1711438235534573684) (lf 96766955749396) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 4764852231) (lf 141303956250817) (lf 14765342762) (lf 4764852231)) (node (lf 57727112241161) (lf 864777999202385950) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8264898033328603856920) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 120958292754452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161191059) (lf 3309861) (lf 14161191059) (lf 14161191059)) (node (lf 131404458745999) (lf 1026927929101942830) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881943) (lf 8264952078723155656732) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372026984762097385646) (lf 130851011411976) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 119309428007049) (lf 3277151) (lf 119309428007049) (lf 119309428007049)) (node (lf 2023609) (lf 1026927930309902400) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 8265096195010743402526) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 8781343811501069385742) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 837753102903230488) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 1080987068958376032) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 8412670162993851039802) (lf 15772459235) (lf 15772459235)) (node (lf 139104664527069) (lf 1062968269248069652) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 140749300564016) (lf 9740205152083657170948)) (node (lf 128105521225897) (lf 1116979578335592478) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695883) (lf 9150422813661565763608) (lf 1695883) (lf 1695883)) (node (lf 136905372803241) (lf 14496981080) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235077) (lf 3375413) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450159) (lf 954862086377865268) (lf 1450159) (lf 1450159)) (node (lf 53332287348761) (lf 9150539909450900865052) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419347177) (lf 129752305336340) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8043618171440365453450) (lf 3211625) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543145) (lf 1008916280780783688) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 8264952085320225423400) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943320) (lf 990910674807488526) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 106113677910169) (lf 1080947482781679640) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 1144039662764933220) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 9298167925027583557696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358887647) (lf 8781415875692177211418) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 8560181050895361425440) (lf 1335429)) (node (lf 8338730055520019054755) (lf 900805696709787676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197695649) (lf 1144052856904466556) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 9150593983432754987092) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 148437156880390) (lf 3227925) (lf 14899970142) (lf 148437156880390)) (node (lf 1941675) (lf 1008898684836642856) (lf 1941675) (lf 1941675)) (node (lf 1744981) (lf 9298194924635115274264) (lf 1744981) (lf 1744981)) (node (lf 139104396091627) (lf 5460875831733246869512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429708439) (lf 3440961) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 900822189384204346) (lf 1482931) (lf 1482931)) (node (lf 123709622509769) (lf 9150341752166807830558) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023669) (lf 1071953477733564464) (lf 2023669) (lf 2023669))) (node (node (lf 14832345229) (lf 3506553) (lf 14832345229) (lf 14832345229)) (node (lf 11584834533905444192282) (lf 1035944475614822484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9371950412022486253726) (lf 8486313017503677579310) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8389615675) (lf 6493992585651732906004) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483200005) (lf 141304358969585) (lf 122056797306916) (lf 2483200005)) (node (lf 6912532515) (lf 1134992877333479452) (lf 6912532515) (lf 6912532515)) (node (lf 1468229558448218118) (lf 6641539518842936737816) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 62129454227497) (lf 12013600776) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 792721504878035080) (lf 3440925) (lf 1071986468182671448) (lf 792721504878035080)) (node (lf 61026184060971) (lf 837765197531136046) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269653364884) (lf 8486258964412544385052) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192090799) (lf 8560027915313891016712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84122774184073) (lf 3490133) (lf 84122774184073) (lf 84122774184073)) (node (lf 466967) (lf 1135009370007896122) (lf 466967) (lf 466967)) (node (lf 9150593986187843240136) (lf 8412553054010376405022) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8121131061) (lf 140752253452416) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365609119) (lf 3539327) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980123829) (lf 1080981571400237142) (lf 16980123829) (lf 16980123829)) (node (lf 141302345490593) (lf 8412553066105004310580) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224768237) (lf 9445525680646158417940) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355786375) (lf 9482770506747171700928) (lf 990910676686536746) (lf 13355786375)) (node (lf 57727649128457) (lf 954849991749959710) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745161) (lf 6862999526919656341528) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 765699901006102560) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29138736029715) (lf 3457321) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651726) (lf 1080971124630487086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571270) (lf 9297969746852769595420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926084202545) (lf 1071977666720940040) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7969822186296669536392) (lf 3490145) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564839) (lf 1080971125838446656) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 8486511167091189219358) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 9445453619753585475598) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293663) (lf 900803497686532120) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 1135030264486920288) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 9150548933142830039098) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 129757137240084) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11342520453) (lf 3547567) (lf 14765572166) (lf 11342520453)) (node (lf 8560118009301034123428) (lf 1144001176099864606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794187) (lf 8265042148516679974936) (lf 1794187) (lf 1794187)) (node (lf 9150666052579048063144) (lf 1933491) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6641530511650192507012) (lf 3506485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 1008905281906409524) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287332425) (lf 9150548916650155622428) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464107210014896) (lf 120956614967322) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1279039888305635348) (lf 3342703) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120639529) (lf 1035937878545055816) (lf 8120639529) (lf 8120639529)) (node (lf 1576329145255452702) (lf 8412553059507934543912) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 113643749955258445145505848) (lf 1153042460416409614) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805813401) (lf 1134990678310223896) (lf 10805813401) (lf 10805813401)) (node (lf 70922862583841) (lf 1117019164512288870) (lf 70922862583841) (lf 70922862583841)) (node (lf 1099008067021611172) (lf 9372081002112122585152) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 140203773386943) (lf 8781442897289941483546) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335431) (lf 70926889525345) (lf 127554087092256) (lf 1335431)) (node (lf 10773348921001831055364) (lf 963856091493089308) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728707) (lf 6641530511643681980440) (lf 1728707) (lf 1728707)) (node (lf 62129454243941) (lf 9150612004428334268512) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13892837519) (lf 3408153) (lf 17181671552) (lf 13892837519)) (node (lf 1450125) (lf 1035920282600914984) (lf 1450125) (lf 1450125)) (node (lf 7852433429) (lf 6862900449926877265948) (lf 7852433429) (lf 7852433429)) (node (lf 16980517101) (lf 6051198663690790535176) (lf 16980517101) (lf 16980517101))) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 963872584167505978) (lf 1482805) (lf 1482805)) (node (lf 119311441666201) (lf 6862999530218191224862) (lf 119311441666201) (lf 119311441666201)) (node (lf 2007219) (lf 14496661592) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165851) (lf 3375485) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845856923) (lf 1117009268907638868) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329633) (lf 8486340039101441851438) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980598971) (lf 8191093040436098662420) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 141304358904001) (lf 1062968270321811492) (lf 10000343173)) (node (lf 11745435815) (lf 756691608145297438) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 7895918115857467949080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 135801498337328) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96767761825928) (lf 3440927) (lf 1071984269427851368) (lf 96767761825928)) (node (lf 25841409253391) (lf 900815592314437678) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232641470535) (lf 7822203199355556839452) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203907735727) (lf 990900778800037896) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954912905) (lf 3424599) (lf 88520954912905) (lf 88520954912905)) (node (lf 516119) (lf 900827140743299136) (lf 516119) (lf 516119)) (node (lf 9150593986187843141784) (lf 7379562407478526738462) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564565) (lf 5682263785514463297550) (lf 7852564565) (lf 7852564565))) (node (node (lf 7010483411371519295630) (lf 711652313336627224) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1482909) (lf 1135024766928781398) (lf 1482909) (lf 1482909)) (node (lf 141302345441441) (lf 9371846808334429126708) (lf 141302345441441) (lf 141302345441441)) (node (lf 16980599021) (lf 8560181044298291658772) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355901063) (lf 9482761497348356702400) (lf 990900781484392496) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 1008893187278503966) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906121) (lf 9150395792063801491480) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 1071944679626792992) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29138736029701) (lf 3244331) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416622121) (lf 1135014320159031342) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 8264979100320919928860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577380161132323209264) (lf 1152999579328708622) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 1135014321366990912) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520916) (lf 9371954882630858309662) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974951) (lf 990900779202691086) (lf 974951) (lf 974951))) (node (node (lf 53330676293657) (lf 963853892469833752) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 1035953271707844708) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132963) (lf 8486529196882861523002) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023595583) (lf 9445804903823055896596) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13490266249) (lf 3227913) (lf 140750776959046) (lf 13490266249)) (node (lf 8560118009301034107016) (lf 810740301231980584) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040714439) (lf 8265096191712208519192) (lf 16040714439) (lf 16040714439)) (node (lf 9150666052578913616040) (lf 135804451749976) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450153) (lf 1035926879670681652) (lf 1450153) (lf 1450153)) (node (lf 48933972287513) (lf 9150593952646429409308) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153054011597586608) (lf 10738565152) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 121506840682651) (lf 3482023) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 1117002671837872200) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862863) (lf 7822320299542938452008) (lf 140202833862863) (lf 140202833862863)) (node (lf 136905641107641) (lf 6493947549655459119124) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813469) (lf 711654512359882780) (lf 15100813469) (lf 15100813469)) (node (lf 11806492703664705568800) (lf 1144040762276560998) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108203214782563847118798918) (lf 9150548940839411433544) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9445881518900173848766) (lf 122056126218266) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597579) (lf 70926621089857) (lf 8191327234213792120864) (lf 1597579)) (node (lf 11342749829) (lf 1026906486276390940) (lf 11342749829) (lf 11342749829)) (node (lf 6778691657) (lf 7895909108658213191704) (lf 6778691657) (lf 6778691657)) (node (lf 66528037642343) (lf 9372063005305799114848) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879440525) (lf 3522841) (lf 15839592552) (lf 11879440525)) (node (lf 1941669) (lf 1116985075893731368) (lf 1941669) (lf 1941669)) (node (lf 134705007239381) (lf 8264852999531353325596) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826572574823) (lf 8191020976244990836744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48929945329673) (lf 3293509) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568007182266614972436) (lf 1026922978950807610) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622493337) (lf 8264952079822667284510) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056403) (lf 1933452) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 3506557) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123835) (lf 1144030866671910996) (lf 16980123835) (lf 16980123835)) (node (lf 12987084341976450662432) (lf 8855337970971087274030) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9372081034554964132026) (lf 93468420816916) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1006706695) (lf 141304224751809) (lf 96768432144426) (lf 1006706695)) (node (lf 15503581351) (lf 810734803673841694) (lf 15503581351) (lf 15503581351)) (node (lf 7047028807) (lf 9150296712871999160344) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 12013649934) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221927) (lf 963865987097739310) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038939215052822) (lf 9297942725255005323292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372026984762366017742) (lf 14765064200) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307280490633) (lf 3227993) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515699) (lf 963877535526600768) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 8265042151815214858270) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 9445399576558056931342) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 783709907374686232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135012671697354908) (lf 1026943873429831776) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1153045214430691488) (lf 8265042167208377647162) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17249050869) (lf 15838904340) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 9740061028098481635332) (lf 3227907) (lf 122057602613296) (lf 9740061028098481635332)) (node (lf 128104984289447) (lf 1035914785042776094) (lf 128104984289447) (lf 128104984289447)) (node (lf 127557845983368) (lf 7896044216647034552344) (lf 127557845983368) (lf 127557845983368)) (node (lf 136904835899593) (lf 12013928496) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108257235091) (lf 3457327) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369155862660497448) (lf 864790093830291508) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 66526426882133) (lf 9297996768450533867548) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192107185) (lf 9933258772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 3424615) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 954873085252239432) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232471708) (lf 6862972514117985091624) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023655) (lf 122055320911886) (lf 2023655) (lf 2023655))) (node (node (lf 88521357631641) (lf 1026904287253135384) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 1117018065000661092) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 9298276008120105762874) (lf 130307766132901) (lf 130307766132901)) (node (lf 115457138711701987074490430) (lf 8560009910810986151962) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1171595) (lf 3162383) (lf 1044956073117417542) (lf 1171595)) (node (lf 163831125229611) (lf 864783496760524840) (lf 163831125229611) (lf 163831125229611)) (node (lf 16040714383) (lf 8265105198911463276568) (lf 16040714383) (lf 16040714383)) (node (lf 15906726059) (lf 15839494323) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838675991) (lf 3359035) (lf 5838675991) (lf 5838675991)) (node (lf 1974449) (lf 1116991672963498036) (lf 1974449) (lf 1974449)) (node (lf 66526963769369) (lf 9298185919634883772444) (lf 66526963769369) (lf 66526963769369)) (node (lf 958547) (lf 1153009474933358624) (lf 958547) (lf 958547))) (node (node (lf 121506572230797) (lf 3424627) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 1144024269602144328) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579599) (lf 9150485872852442087464) (lf 140202699579599) (lf 140202699579599)) (node (lf 136904835801273) (lf 9445426601454356086804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123708011454617) (lf 783712106397941788) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575585) (lf 1135039060579942512) (lf 12953575585) (lf 12953575585)) (node (lf 131407277777123) (lf 8855464086054305038408) (lf 131407277777123) (lf 131407277777123)) (node (lf 70927023841393) (lf 129757137289242) (lf 70927023841393) (lf 70927023841393)))))))
set_option maxRecDepth 524288 in
private def p42714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd41e083e707c62b44595822b061a46a619e88f310e2469e48583f2a2a345348c491991c5607f42d685b30c2a13648d387750a3a14448a891ad23562cd440c91a8a35b46b402e8b35103246345bc51ad939620648c689eea3570b540e1875d235220644e58b39167a0db43ac80ff090604ac44a889b10e221ac49988cf097a0954213822b16922acc35e83e70fed46a600d800b03da07dc078918d173229ac5178e9f01aa27ba74fc08100fe3a3c74f819f1d29469e3658b510cee20646028793234b1d148d1c6990f9d4666009800b22df115c0a1807a9c5745348c7879323161dd48c4875d0d9611c4233915105ce463471587f50fe20d2436185ff0ca6191c392849b234538ae2378467233238ac3f783e90b0e14548d288231582276c8b78b64a34b2acc4e58b3522df01748b74e2ba31e1e4c3ba875d0d9611c4233801d00161fcc36185ff0ca6191c8d1849b0e4a0c3c1138e2b10462d1456f82131cb138ae18789db177a2bbc5b2821300ba38aa8d1d19f104646865c28bbd083e2d928cfcb39233b2d148cdc41f16694666237846703ca14642c35197836e161a8cac07f00fa02c28c9c07b0161464603f807d016946268a6807f00fa004c00580b1016a115c03d918923161dd42929173231a463e8c78823102e2d528c7cb4110322f328c6c79305321f3a8c5cb5110462f228c4d14d0d9614ac33a867716a2171440c8c050e8a1a648c3c2930bd9460e089835aa2ff090c1ad516b80fa3a12743c16d1d0d3ee62138fb8a2b71d6435084270bf945368a682d522b61854238846700fe01f4009800b22fe45ac3718a9b17f21b0c3bf87750ca6191c5b88bd905f62d341499183016201ec292841f1721460e5ec801b0016070c8c1821315f645b409d8183077203c45fe851d230b206c5e25183878a0d9c1158251119a21a448783f2a30321b444e517f85fe2b328b5d14d22d645f617f8bf8a2f716040e051798a2e14a48bbcbc908de119c5a884b110361d7460287930fe21fcc1f48586a2eb0c443ae879d0e4945ae8a682ff22d545c61a48724859f1d5c2e182cea2d70b5454d822b22d645c4290852516e201744f3517180fa01fc02d80b1038611bc2338b9122e22dc402e89e70a3214ac0f281ef175a2f1453185870ab2159484751718eea1dfc3ad861509b2149c329852d0a2a2f145f489e7175a1d5c07f917110e224cc86b85610aca158c5318c0107d21fda8b8c36d112a23240938251019603641088afb22db0c3c195516b953608ac16a86150026002c26c916b22e214ac28e89e700f62e441b68255119e21ac44d916ca2e301f48b885251e3245ce2378557077a15628b8c013001601ec8b7c08300fe3b1c74882b91d6145b603f807d0162070c095812d01fa035453181e1144d45ae30a84d90a4e194c29685210a2a2f145f489e717222eb43ab836d090603fc12a88c9119e21c44358933113612ec2cb812aa2d3007400583b9044d459e5518a7f10362a3a8b2c9db13de206c4e551638026002c8b0c13f00f5457e6028c0910062d428aec78f07230c341c8515b85ce45328acc05b0165455e22b807aa2ab01ec059515380fe01f48a980b2a29b01fc03e8013001645348a8807b22a7050c05a515180fe453e03e80b2a29b01fc03e84570165452e4078b4ca293269449951478f261fca167c4270bf50b36166834f059d053e1c0810b029d081e1038242912325ac4485145890a12b28a1c54102c5358e1b583651ac545063b0810b090a134289fc75b0e7e446a89ec71d0bcd44ee1e2913987f644de19e90e5121544563ad9114a26b1d7c11e85cb0c1917a6388871f0955054e2f487130bdd052e0a98345029544ce1c0815106aa09ca898c74b0bc944be41c83dd0fe944b61c08274a2570df40f3815092d3131421a486590ca25a248ec983123944a63ac84bea24f0dfc3c45125931623da21bc415086d448e3ad912187061e22258cc091792203c5a844a989521c54258511f8e221c7c25348df92ee237a88ec10b02a109de11d861084e309c41a18276a2370e0c3c34c79820e04142c3846f004d31de63b8c791902136c644511981d212b288bc3850f1144561c2878698ef31d463f84df18ed31d627284f118e9444e11f85c50c19444639f8780a21f2a0c3138b6ca1eb111c87a48d59326234a42ec85d11aa09f2886c1952217011c04651098056093403148db90ca236a883c67908e5231e4a488c6a20b150c3925103a1ba09f2880c99511a943fe01f808ea1fb0ad404750fb811e437686e88d4a1f3151c23950f78066092422090f5808a018a879c2af04f943c639e8784a1df00cc12585d3042d43b61be8412a1d71c3449a90e9933625f2490c9931241439e19e88e721cb269447950e3808e023a86ac3e90f264352870c99310fd22864c988a0a1bf228c86ec995110123164c188c4a1b70cbc19b83f6a1b31ccc3d3494f92a2253a86bc483097543563ae857910561fd2869c75f04760d6a868c47f0131433e1c0810b0a1a134c133814f08ea013c03c8436a19b0f1c0e783faa1971d7435e90c9847e184a863c23b0c19431628b8266a187133c26b810b0a71430630b85c30ba9099e08584d084bf099c12f835a9c2b1d5c3ac8e14a17f0f0c1e28d98a17b0d7c1fa421f8b8617e210dc21b043e009a3b3c7530ecd315e1af836918ad) (ReplayFast.packedGroup 6 0x40ea8b3c0d91f2943ae4f9880113dd392e00e80130fe61fd435b86b1098e45fa721c01d0e86002c39f82270e821cf4388875b097e38ac2378ba5176a084c7218ba10aae206c40b8801167a2eb45dc903b07ba18743f986b11751390e39f8ba504261d045c0801d0e86002c113801b002614ac29380f513ae01ec5b080d900ba3a5a2f7c75b097e13641a0835d06fe0e142f785210a1614745b08b3d13ae47245d0805d0786208c40d880f03ae2eb45da8bb902561e4c44c87f310d21adc4878e299c862afa2f7c4bf1c520e141bf835d06820cfc3ad8083010213642f789d317022ce428a851116ba2e1402e88231036203c0eb8b9117322e74095879311320e643f9886916261adc48783c31576390e16b83f29c530de41c2837f06ba0d0419f875b0106020426c89c315be2bac28a851115c62bbc02e88231036203c0eb8afb16062c1c0958793112a0e643f9887115b61adc35888f3061a0f0c5558af704561d5c19e45ef8036002c1bc838501ea0dfc25f8e2b0026136439d85ef0eae472c06c8e4b21d61454288807b1c5201741278b3516ca390c41182ff16e143ae185835d068a0d04040807f167a0c744748867112e049c0e181cb036e294a2f7c37f06860d0425f8e2b010601fc8b390eb167a47242f7822b157e0b4c35986bd175a20345dc50eb9c5612fc8b390eb2396036400d800b06f20e1407a877706fe004c28a807b23422cd402e8ea10c7618d45a68b45238b171434a85e4a343002c00983850a2a01ec2888e2b097e459c87591cb01b21cec00d837901ea0d741a2834306821d6c233808100fe007c26c91a10e3a183c4b481c1239a2d948e28a56a2cf43ac00d800b06f20e1407a83450682020403f91670382471a8d0c341067e020c04083990a2238ac25f90eb2396036439d835d068601fc26c91a1239a2f4458d880d0bde2f141158ac10d660b4a8e6c30b03ae049c44e831d10da23ba8d0c341067e020c04083990a2a14443bb875b097e38ac3f987f50d621af426087250b8a46844118b27159a08ac2f751cb870a0dfc1a0875b1396278c4eb8511229b276c8b28823101e279c4f987930d621fca875c01b00160de41c280f506fe0d0419f8083010208b487585ef229a47261a0833f0106020458b83990f3a1e5c5dc88031769471e009800b13c62ea452f80d90a2a01ec5b691c580ba3a7a8b3c01b00160de41c280f50026459c4f18ba901b21454262807b16da470e02e8ea1237710fc74c51678036002c1bc838501ea0dfc1a0833f0106020411690eb0bde459c8a6c511229a271c8b287970731453606c914ca2cf0d141a0833f08de119c041808100fe2c5c1cc879d0b0a163c2d681b6a29b0e141a0833f01060204009800b0a2a144403d8a9f16ca2c3c40783990f3a2df2875c38506fe004c0058b3d1396145406c807b166a2a7e02e86291d4117be39d830b070a1ddc1bf835d07860cf4479887111ce0c7418d80d90422084c4eb89df0a22459434c85ee897f38ac041808109b22a7c3ad914d153646ec54790eb14fe459c407873d154e1e0c3c9833f06820d741c283790fea1fcc1cc89bb14ee158435b86b114f6075c1858a73152e0f0c3ab8231097e2a2c2858581150e28dc06c80fd2383049c8dfc33d21ca225225fc75709b203fc19e88fb10da24ec86b84bf150e109c2908a82a1d746ec547914d15361d6c0418081003a004c26c837f0f061c4438b87270e7e1cf43a0874315262a8c5438a7710020c2c55383dd0fea1fcc1cc85610d6e1ac453d8a9704861e3c3ab85c306b603ec2638a8b090643ac86b51bba29a2a6c009800b0a56149c03d91baa37b08fc3598610a37701fc03e91b985fe02ca8dbc8991316243a8a6c75b0026002c8a68a8f0a56149c03d9189236e29fc1bf87830e221cf48978aa30ffe2a9a8dbc75b103220345518aa70e7a1e4c3c183410fe9462603f807d0b5a02c28a6c75b1046205c53f8aa306fe405639e87829c5745347158a9f202a46dc8c4497592ee25d28dbc75b0a5614645478823102e29fc55191b587ba1e4c8d6cc790fe9462680a877500fe01f48ab80b101664624547882305f629fa8c4c2010b6629fc40c918d1545405603f807d154e202c4068a8f14fe14ac8ab91889c57453471590151812202c4068bc916a201fc03e820122a30bec05a501580fe01f400d800b202a42cc8a8880d168214ac28e85271396455c59c8b35016201742d681ed03ee291c8db8a0aa2a301fc03e801b00162f44295851d0a4e455c4f98b9d16fa02c402e85ad03da07dc53780f122a228ca859c82310162d6280ad1b50a5614b428c852508de119c2c2808100fe01f48a981fb235a0bc48b1813522e606e40c890b3101628cc5378bb90392159480a50b38d9611c423386c508de161452b8ac117a22e843518569216546de0789150a3670db412a812b119e25dc44d51af843e21bc4b14e2ba35e455c8d98e2a8353006c00984c7035146d68ab91b380fe01f417d80b2835306a408951578026002c8ab51af9c560f741be91af028646c617d8412a35f38ac8d6c07f00fa07ec05851ab97422f042138b6498f311bc233808100fe007c00e80130016161c63c81e7036d462610080b0a2a3035474f4e2b8eba45348c481c3233238ac2d681fd22a2149c2878b5113d62ec416e881906ce1d6407f8c050f26)) (q (ReplayFast.packedGroup 6 0x3a7c7578b91173a1ac47494eaf81fe3aba768d14911293a7e4078e9f1da247443c98b9c9da30d847574e9f88ce007c407801b08de12341b084710106020400e83990e4a173474f85870fea3b4274fc317010201fc0db8e9f03c20efa74fd1a3170311bc5c04b0f803e006c237848d08e2119c040807f003a45944ed914d1d3d1af619984b3003e006c23785ef0a42123429383850eee0dfc1a28341067e12fc1b0875b1c5611c4233808100fe007400984d9161e10e47cb86bd22ca276c74fc823101e279c4f987930e4a1fd42e685870d2606dc3e78b818312156235ec34306820cfc1b0830b0eb2020c04080ff1d3e2e1435e8b8123a2203c0958b9d112a1e4c438839911e62c4c1e1833c9f2f2ce44e58e9f89061cec06c80ff0252225c4338be9925a1262587c5ef0a42149c1c2877706fe0d141a18341097e0d8418b830b06661d6c715801d001613645f48227161e114c74f8b3913962d1439d80d901fe084c094831f1d433a3c44b4e9f8036002c18b80f506c212cc2378467010201fc8a680ff1d3e46a42c281c11d42203c768cb9d1d5f1cec06c91cc9d4311bc25984670b0a2e145de8bd114ae036410985691f2d3a7e74f8b85178a2ef406c862f04263e6274fc3610616075c411812b17222f6444b873b01b2084c43388e9063d2fa62e285e50d321a548c78bfd230a2d32587c4b3003e006c237848d00160c5c07a834506820cfc00e8227161e11748a68be91d26181c35887250f26463c8c28bfc9d270d0c1a087f30e3a18325f4c46f08ce020403f858503823a4c4078b8517d2295a749cb9d14de2fa606c8e9e961f006c005831701ea2ce44e58b4501b2084c74b45ef870a0dfc1a18341067e0c5c199875909661d6c25f8e2b08ce007c00e80130016136403d84350bde147475080ff161e017475d8be916923a9411391c716892fa602e84670026007c21a834506860d04237808100fe2fa48dd858503823a4c7528bc1101e2fd2752c5c50c1d3a4e18b801d0016089c749863517ca203c5de4e93810201fc7498ea51da23abc0cf821314b52fa65f4863b1d852fa618b801d00162fa430785c5044e2f648e3c213239146ee1a18341067e0d841858083010246a45e081d7103604ac5f888950f2621c41cc87f311e62c8c35b83c3159208ac19e51a98d62184275dc629084e3aea587c3610616020c0408b3516ca206c411880f03ae2de45b88b7d0f260e643f98b0f0d621adc1e18b6d156e08b416b91a89d4312cc2338013003e10d44e5916513b6273c411880f13ce27cc3c987f30d621adc4f189bf0c52109c16b82ff20b117be19984b30026002c1c2807b06fe12fc1b083170eb638ac03f807d003603d429885ef1396274c72189b7078e02c439d830b00fe01f40e181f7016626cc16a80db07e60c7474ac90d1d1f266c4744e43868a0d04040807f036e16b40e045ef803e12cc2338013086a0d0c1a0836106161d6426c80ff0bde2d7459c805d0d7a2e04095889510e223cc19e83c907860f1c5ce8b13149e15e4714c79d0fe92e061a28341010201fc0e181cb036e293a35ec22d04562e3455d8611237a1af45c8880d173917be07f84b308ce004c00f8435068a0d041b08759010201fc26c873b01b2470c59a85ef2312070452583c7048e3f4c79e819f1ef5091e1b0830b049a091c873831e957f21c4479833c8bdf03fc1a283410eb2020403f81291d1e3a5444a88711266435c2b0819f0382292a199c75b097e38ac233801f0036004c0058e430f060e141bc83330a3a144429380f517022bac4eb843516c201ec19dc0d923850cce715875b1c861e0c2f7833706660de41c2837f06ba0d0425f833b0a4214545c08aeb167a275c5d0873b01b2206c411880f03ae2ed45d68bb9063a1e4c47487f310ce1adc4868e28867738ac3ad8e430f0617bc19c8337070a0dfc1ae8341097e004c005807b0676142c59e89d717422d8440d8823101e075c02e8bb5175a2ee43c987f30d6e1ac455f8ba905ae18a41f98255153f243c466c98b11990cee3ad878306f20e141a28341010201fc00d800b01ea14c419d8aef170a276c5b280d901fa01747508a9f14ad0cee3ad8783070a14c41bc837f068a0d04040807f238e0cec56f89c3101e03f4583917b147d0cee005801b0eb61e0c1bc838501ea0dfc1a28341010201fc19d8b3913962cd406c80fd00ba474c5234a9fa376070219dc00b00361d6c3c18379070a03d419d8339066e0d141a0808100fe208c40791cb01fa2a7c527917b1739472e4078823070a0d741a0833f0eb6472c4e789e713e618a43c987f30fea1a7435b84c10b0226fc39289b705ae17040e783f30bf2242c8eac9a512b52a7e040807f01fa036454f8b7d14de01748e9c1c11d4246ee26291ba953f1e4c3f987f50b02292c5318a9f0d62297a8e3c01b001603d4237808100fe45942ab80fd2342474406c91c716aa29ac40781c10b0230328e3c81b238e2cd28e8cb9910362ce28d0cb0310362b7a721c4bf1c5611bc009800b0e7e1cf43a087431c862bac57985150a22146403d8ae30aae270c02e86351d99390e00e874300161cfc11387410e7a12fc715846f0036004c72185150a22146403d855701ea46848e7c9d317122d74109805d239318d475751a1a342084c4ef8b6901b2471e02e8e9ca343459c4ef89cf0c6a) (q (ReplayFast.packedGroup 6 0x28ac5e481f516a2206c1de8c04a07714245ba4fd393d6070c57f836101a60c644748867112e049c07f80fd1762299c0f584b10c230fa4308431986c20c2c041807d06320c7410882130e6a2f7460283b30d32462c8be82a49f2f070c57f8361061607dc51581fd13d6034c7cb889710ce23a418c831d0422084c393873517ba301434c913d0f9d3e5e26c812d024e017407f8b750a1e2ec2781c867112e04a4745c05b016104ce0d481331f2d170649e83f3048f21bc48a41338352091c5ba85c1097e38ac237807d0036002c0b5813301e204fc29485591e563a2c12683251e0504ce0b581a9048e2dd42e08b9508de01f409985590a5227ac06a8ede9db3020403e8ed88267020403e813317023dec7d1c16d1ddd3dee03e8ee2826706a41238b750b822e54187801d00263a4c4f5852906ee145c0998f7b03ce45e48c584b117f21d741f486b10d6e45fa7bdcbb1179211bc233807d14ce161c2b28f289d2701f47494e9f853e1bda749c0d51dc52e0603e8efa848f06a42e084bf1c5611bc21d8b8113d60ddc74991630286091c5e48f7b0ab23b3431d863517f22f743a68e9f180a206c4008b5118123e6e1838f9987ba104a7bdc46f010201f40c883bb0aad091e0d48e2b097e17045c089eb1d2610ec009916306ee007c2338513086a454c7bd82471f1e3e5e1db8a2a9f1f11bc0b5855d1d99091e31d86290c6a2fe45f68bdd0ebe17143a682470bc93dee3a4829322d93a4e0d48e2b097e17045c089eb1d263aec1dc8f3d88de15742268ecd80fa3caa75dc07f00fa07bc0584e9f8c7618a45fc8bed0d2617142f24e9788de01f42ae8e8a9d272e5420f8bdd0e9a3a4c2f74b81801610ec009811500ba01ec29c8b811d9a2e5420f8bdd0e9a3a4e3148bed0b8a08942f54e8da36e04aa63cc98b11312e0603f807d0b6602c22e0c3ab0b8117be03e8e8c8b8306a42f78b511702302440185c0970306a45a88e2b097e141c5d8851b16ea119c009801f086a002c28f807b13d6017475d8bed0ebe03fc26c8b8118f21ac43f9871d0c1531e626c8e2b097e06a428f89eb0a362dd428384670026007c21a8bb101fe002c03d805d1d762fb45a88b810ebe2fe440c8c050f2646243fa4b818ebe01741a783e707d246a45688a6717f20b6411581cb0c7646ca308c08100fe043c8bd45ef83520eac5e48b51103617061dc8c048667016c22e41a9897e38ac233801f0026002c3ad8333096606a419d85c10a4214943a0851d086a2b8c4e1807b0f062bbc02e834306fe3aec56f8af71046203c3088afb0d622c1a2e0ce2b067606a419984b30eb612fc2378467010201fc2e08aef0bde1cfc3c18341068a0dfc56f91a11046203c57d8b070d261e4c3e787f51702465a2f7c33b15de2b9c259801f003611bc246875b08e2007426c8af30bde14b44e180ff18f21e0c19f834106fe2b7c8d08823101e2bec58387930e4a1fcc35885cc98f31d643ad87110e7a4684581881710022bec58383dd0fe61fd434e86b10ac22bdc86b822d0c3a087c5b2c93912c325dc4b045ef86762bcc573841f15c5170619d8ae70966119c00f8013001614ac293807b086a270c571805d1d762bdc1f7841f15e50fbe3ad873f1d4a0d0c3c1433b8eb61d0c1bc878283530ccc259875b097e38ac233801f003a006c009800b062e17043c187130e7e1d0411381a90a56149c07a807b086a473c1f789df06762da21f7c213083e273c06c8f991d2e18bc30e824f16e22db47cd8f8f048f1b7c30541a9803a0c5c0058e2b0eb617043c1873f044e1d0439e87270e2212fc1b0830b06661d6412383ef03522e645c488171002084c5c88b9d07ba1fcc34e86b1171a0c6c116861d235e23c20d4ce2b097e0ccc3ad85c10f061c9c39f873d0e82007418b800b044e0fbc12387170e2212cc00985ef17c2205c4008bd917ca0f743f987f50d621adc63c824306b606a4587c2fd082517be237855709661d6c20f85ef0a5a2de44008b7d07ba46b22f7c213062e006c00580f522ce27bc87583dd0fe6205c81d89e70c3a1ac44f143ef88de155c005831700362e145de8213083e2d9429680f522ce276a123c00b06c20c5c1858759003613642f78b0f170a2ef4109831b11d2219c44b841f16ca14b407a916501fe03647cc812702520fbc1234b0f8bde0d8426c881b23a22f841098b0f22ca14b420f8b78961f0c2c07f80d903ae0c7c35ecea1024d17be237855700160c5c00d8b39168a084c20f8b350a5a03d48b391648b8312fc1b0831706661d64259875b1c5611bc233808100fe006c00584d9067e0d041a2837f0eee0e142f785270a4203d435e85c116722d044e5873b01b203fc5878b0b1d262d6474f87930fea15842c390d7036e24cc0e188711d5f22540934e9f96721cec23780830102155c7e68f791f420e2c1234e938eb212cc23784670fa2158c1e78585048e3f4a587c08301020e643cb879d16aa20045ac45c18966007c00d846f091a002c18b80f5068a0d0419f8759161e03fc7498b8509061cec06c85c10e3a3a7c58d879722ea2f344018bd09d3f1cec1b0830b0eb2020403f83c3048e0c7479e8f7b11ce21c449990d70ac2067c0e08a568b830d84185808301020e643928b1b0b820f0c123831d1f463dec473838d12f721c44bd870c9d2703fc1a28341067e0d842598823101e) (ReplayFast.packedGroup 6 0x18cc7c751d99546204454d51d788260d0c1645183810201fc2bc81b8a2f31d7400d80130fe61fd472591791dfb15e48c14e9781060204188879d0731390e25f813300fe01f400d801300160eac1d880ef1c8627bc4e189b310223bf41008f7b01b6274c28d807b015d390e005801b07560ec407784bf0266390c8be8e97239f28bc4088a26a2fb2c0c4088afa9c87002c00d83ab076203bc1ce83dd22f60bf48be82010826390c8e78a3f1406474e0e28b80a39f0dc43a984d906161cbc74b89ff140e27dc11583cb01fa0cf4479887111ce261418e876d01b218f4509851b141d45f6005801b01de29dc4fd8e9781a63dea715c0ff01fa294a5e6cacd10222b5225fc1331c563a5c54789db06de45f48c291cf035245dc8bd8ac104562f3439481a90ea60eac1d8839d097e286c58d830b01a60f2c873831ca39f45f44ed8a8f003a006c005879307662d0440f8bc50d2e1f3c1dc83bd0e8a2bbc50d80ef044e2ef406991c984263e528bed17f17a20ecc8b24e978266204c74b91cd23920ecc8be51cd87662a8a8e4ce970266204c715875309b20dbc8e4917713de0bf48bd8ad50456472c8e691cf23a6225443888f3067a0f2c1ce8b2ea3a7020403e812b0252070c0e980cb032228ba8e7c30b075612fa8e6c07f00fa45628e5c0ff01fa2ed43088a6aa3930ecc74b51c78f9e01ec36f80b2a38b036c8ddc1571ef13a5e0998821100e207471587630036002c26c81a9169a29fc5ac869706de1e4c3e783bd07721d1c07785331d2e184410151b596b220845e851af921e46b64c58988a3431d7430a86270c662d245a291978d621714306834f0fe5463e1f484c10b0d461607f80fd1742184452b517fa2fa2f443fe8bcca2fb204c4038c0ca2f7020c03f82f3207545e600e80130d621adc1215177a2ee2f144098bfca2ef204440e8bcca2e7286c4038a329c5738ac8b95167839a291a89ec12b1deb46044c74e2b826613642508ef5031238ac3e683b3040644f48b2c80710122d0289ec1330ec6020c03e913d16822f4440f8611178a14dc17f82a5210645a289ec1330ec6020c03e881d10422d345ac82ff0c220a948b485372107196c37b503b8d6e0b327c6c2550eda3c0e467897713193bf617e89e69deb38ac2aa87cd1dea2a3c41083b314fd3bd61dc8ef515de276c50d80d307662d040e88f8c9deb0dbc403882107663a5e040807f15be2d644e58a0b06161cbc1d380d303a62c2c18e8f7311d2055c4338a47112e0fa40db80fb024d38ae237855b076206a225fcaef10262c0a199c76d063606f67478986835306a45e68815168106a6409882116a904ce25f81a902662bfc1b08333037a06247158e9717923bd42aa8c0510360ec45a84ef588de0ef42ab4e9793d62bfc185808100fe01f426c85a50aa615440dc8c05172a299c39a80d901fa0c7478188e89c5706f41d881a91d2e30147158b51103620645e48bf90a3e14a45ca8b75227a1a540a982930ded3a5e1de81bc8633041c1f481b6837b0ccc25f81a902662bfc1b0846f09b228ac74b81bd038616cc2ac8ef513d6034c18c88e910ce225c093812d01fe017481d8bb09deb0ccc23781331d2e06f42d98559093e06a45e484bf1c56119c00f80130a1a148c5d8843516ea3bd40fd81e5231645dc2588a670b0e2fe4358856517da109c8414e978036002c25080f6837b06a4515833302662bfc25f8e2b010201fc74b81bd1dfa2f240e981c903aa27ac5338b51020e0f6c0db4efd88ce007c009800b0a3e146c28389eb00f62dd421a80d3238506f6515846f010201fc03e85590b4a06e453381c722a22d420dcc1b906a206f274bc1a9026638ac74b4edb85fe1bda74bcaff14563a5c03e8eda9deb18ec314863517f22fb48e28bdc9d2f119c03e801f0026036c0698b9513d61434291843516ea3bd421f8efc866706a4040807d1d2e0ccc8b1c19120b328ac7cbcf7b1e7b2e04040807d1f450cce79e8e97035204cc25f833316ea3e5c1de84bf035204cc74b8f3d06662dd47cb8e2b08ce007c00d8013001603bc2868435076614345d8851f16a2462c8bb84b117f21adc358879315a22fb416b9058a1d71d748da4f9795fe006c0058c050e6a3e5c077851f02822f244008817103630245fc8f9b16a13e5e06583610616020403f84d901ca27ac18e805d11d2219c44b812901f603fc07e8bb114ce141c0db861107b612c2199cf3d097e06a40998e2b0036002c29180ef0762148c4f5851b179214245a881d706653cf674b84bf035204cc79e8aff06c22bfc5ca873b0616020403e801b001613647cb8191019603d428b831d17623f4e477848310da24bc24c4f3d83523cf27cbcb9515fe006c0058a2b01ee036c7bd4f3d96ea106c5ca4e97826606a425f8e2b1f2e2f247e9814321d6143428b8b9516ea44f474b914d17f207ec8c54e97980a206c5a881f11e7a3a5a8a6c7450d26179438e87cea27b107c5ee50eb9fa6050c0d48e2b097e04cc7cb8bc908ce007c0098bb103f62d448c584b122ee206c5fc8c050d621adc3c98bed08722b4416b905908ba14ba82cc5230e8e2dd43e784270c521b7c82c4333976203fc5e48467003e004c26c8b51231612c48bb881b17f21ac435b8c0517da10e456887930e8e08b416b83330f9e46cc349861d17b93f4e0d484d9097e04cc7158f971fa6)))) (q (q (ReplayFast.packedGroup 6 0x2f942138bf50c8a17ba566c36b0b66070c26c872d159a38f4096812b01aa03f451981e314dd38f63a984d9113a21b44c7876d0c2a18cc5a4d14d17c92b3603f807d00b646e2503c4bf13c616cc0e182bb02661d4c26c8b59139629fc4028371169a2b3459c8a07169201748ee8b35112a07b42878871148e2cf471589330ad2435a5a4c72d06e21d4c5a4812d168a2274319886d131e1db25a4c72d06e21d1434987cf0f2e2c2c1868a07025a225c43388e9063a2c4a503c0d501b2281a566c805169a0dc43a98467003e004c26c851b0a0e10d459a8b3d0c7a017407f812b112a2274438886d11e624cc4c7876d0dfe1c0439584bb097a2d143eb8427067a2d24114875f0c8a3a924f1c2bb097e04cc3a984d913c62b340658e430a36141c71e881f10120dac6008aa713e62df45dc863d00ba03fc0948895113a21c44368933131e1db437f872b097a2f94213914d0c8a2fd271ecb59139638f453f4e438036002c07883bb01e938f61b88753010201fc26c851b0a0e2cd459e863d00ba03fc0948895113a21c44368933131e1db437f84bb0ac215a40dc8a46959b278c040807f00fa004c00581911752282c4e58f7b01aa2b3459c4ba980fa02040c8880913e628cc0e88b8093c7020403f801b001616942a9854f037203c4195880913e628cc5ce8ba914dd0cae00d800b01e2020403f81b914162ce44e58ac9148d0aee25f81330036002c3ae8e430f260aec4f185b30b4a154c2a79183225e03c41958e3d14162ce44e58ac9838a2b2271ec01b001603c440f89e7144e2e445d4c1cb1593035454b49e3826612fc72184d90576278c2d685790ac215cc56483b30656272c56dcadb162f020403e819123a6282a56dcadb16270ee456f4adb8036002c18b83bd01dd2b3628d919295931d4c03f807d0026002c26c83eb103e0dac19589e7175a478c07e81cb025602c444a807b10e2146c49990d71721278e3c9875d225e1fd41e083e307d20f9c1958ac913c6272c40f89e6959329fc40f8a9a93c703f41b891a513c5281e50583bb15bd278e3a98a07103e18e45858ab3168a0c3411589e2940f1d4c5938acd17b20c34115863313c71cac8f3432b948e207c53142bb8f261d7400e800b057616cc2d687f50fe20d24358832b0e921d141138697010601f44ebc2ff05490cae195847108de01fc03e801f003a006c009800b0f9e1a4c36f85cd0e4a12342879154865701fc03e801300161d1c28d91c685771e4c04080130016460c58b82bb0e4e1cac396872f06561f3c3498b451526296c4ef8b8915e6072c28d83bb074601ec5b48a1f163e01740ab8ea286571e4c3ae801b001616942a9854f0fea03c45c48ae706820d24112832a85772c5c8c187930eba020400d800b09b20aec2d285530a9e1fd43f880f107820f8c1f386b113ae281c4e589b7137e271c4d989e305ae055c0e386271fb21b8c7ef4a07940e291c51d8a5f149e27dc16b862703a203547c186e31f15281e50381cb038a282a503ca971592281c06a8b12959303f41868ac901aa034c1dc8ae695930dbc3a989ff144608ac31391e6952f020403f8f391f12067c7b949d78036002c0788081137629fc53d8a3713f62a1c0e5815701aa3dca15dcb1723061e4c3ae8753010601fc03e84d9152e0f041f183e70fde1fc42b0857313ae26ec53f8a7b14e628dc1b88e2b061a072c74588b311e6069c19e82b7057640124ebc7930eba2a5c3f787f10ae60f9c1f183c1162e460c3a984d906de2b2456d876d130a21c44798ba9136e26fc4eb822b02060cf25d4c7930eba1fc42b991831c562ea23f7c7ef0b752ea61b783e70782460c3a9807f00fa136456d876d130a263c438886d11e6227419e822b156628ec0e58ba895b70d3c3ae807f00fa185431e86270c661bb43498b6917aa02c422991a89593020c03f830b061a2c2c4e38aaf14862b6c16b81cb0e9239447278e3d0f9e0ae436f8e56952f2c5c8c187930eba1d4c26c8e970fe61fd434e86b10d6e15842b98f8f06e238ac54b8ac906160c348f48b0b155e290c3a482d703961f3c36f8e50952f01fc03e8a7f14f629cc51b8a97061a0f0c0e58231067a23cc745c871112a2ea6745812a962f460c3c987a10eba44bc2d29151162e4732591c2d501692c5e3ae912f0ae613648bd83dd1d2e15843f986b11f1e38ac1b8869d15920c24185917906e647a2564c75309b22c5c5648b23175208ac1e5833d11e623ec438886d130a24ec3b690d70c7a2e3428d910e962f1d4c313822d0eda261443888f31266256c19e85f90e1212ec58b83cd14a547a63a98aab15ee2b6c11583cb0c4e0c348f3c33d0eda23cc8f2c9a513094546393872b0e5e1f3c1d7869315e53e3e3a989bb136e26fc4f189c713ae0dbc11583cb0c4e0c34081833d11e623ec438886d130a24ec3b686ff0975390e25f8f8f1c8616cc03f807d22a1478e03f807d1d153e3e0998f8f23c3478440a8811169947865fe881f16a9477e35883e705a5477603f807d09b2016c02e8b350a36143c0588b39167a070c0fb80ff024e03545054f8d86de1d4c7c651db92ee233a8ccc08300fe0ba481d4f8f897e04cc03f807d0026002c26c82ff016a02cc0e181f700b6466403d86f70dea146c34a86b10d6e3e3c55189ef23962b545f88b5505ae08ac31391b29f1f205453f8a0b168a) (q (ReplayFast.packedGroup 6 0x208458d49d78fea285c467c3e70d8521ae4358bc517f220845a6486ba31621ac40e8b4090d7207c4108bc490d311bc00d800b0ab203dc7cb8a1b1416208451545e1828601dc29c44bf8d2e1bda258ca770961095e25f8b4104ae2f4225fd0b32296300218ec75d07061e0c33386550cc21734392834906961fcc36182e585ca0b2212bc80d178904ce577882115bd02c618e813304ae12fc4108a7f103a2d340588b1306de1d4c041807d09b20c2c397876d130e1a5c43388e9063608444eb425787660c720a2c7530e5a435c3b680e3a3ca24ca058c133097e2084403881d028a0c7405882570c2a178443480e3154e189c3198bf517ca17143a286930bc9038e1da80e290d32a6c6008a070a2e43aa071c37d08de1d7487583dd0f26143430887f30826038c2ac86df8dbe1f3a2f0ca77169a29fc3c991a0897f0c741d9813301622a3c1b7831d04ae1d4c041807d09b229dc5a0875d0f26207c5e28a8315d62bdc25f876d131a21ac467825104221a5c4eb44bf86de1d4c37e87270e561cb43978bbd170a2bbc349850d0a460c3c1bb80e915ce1f3c108849b04a21c9446485c510e22f048d5895b0bf5051618e80b104ae04cc3a98145027612fc53b87930bc22a3c5a0836f103e2f145418aeb15ee21a438087270e5a1cbc5c28aef03ca14348b68a57174208441e3810304a20cf487288c890d32bdc3c98aeb06de070c3a984d90eda262443481e5121e295c1e383f295ef0b5c8cc8ac095d71d7430a86270c662f048cb8bbc95cf1d248b64a83810601fc114822d04562f048ef8ac08bc304cc41084bf04ae02c418e8a77103a2d34573850d0f2629fc8d0846f010601f400e800b03de282c2ac8a8305fe1a5c15287cf077217841134ae794fe0dbc3c9875d03861d4c2378467167a07bc0f28a0b148e161c2b281030fea0f041f183e716162acc186815704562a2e0d2833d224a22da543c10321ad2a0e237816b0ab23b3253bd165236912fe0fd8256863b02c412b8133035207ec12b8133016206a48bb84bf22fd0aee50d8813145d038e3ae846f08ce1c4438b87f51c96161a058c2570266020403e84d90a3e14a415d81f301c606442a980b1075a478453b831d0c7a3aec02d915305ea0b545418f8d04562acc40a8ad495071ca43968b98863b2de440a8b34816301f403f831d016129de551881514fd294e1158f8c863b136402d915305aa0c7439782ff23b2478450382f11f1a08ac5e64a3387c63a5a18ecb0322fa20541838ade81c702040f9807f14a606e428985290a3e136406580e3027e0c74396872f15cd0c765198753063a2a1c5418a8b146e120c0818be910ce24d44c384bd147f10fc3b6431d9466119c009801f086a1d4c03f807d063a28fc5738ae315d6040c31e84830eda2614438893321ae12f42b48441084e107c5838af715e617148658aab04563e3416a80ae863b119c009801f086a1d4c185831d11ce23a4438886711e6261c3b686150c7a18cc503910f16c2292c5b4875f1d4a040c8de8229067a0f4455b4a5383e6020403e85a5032204fc8c448f186161cbc3b681bd063921be43788f094670dbc1b28a7691370c2c18e42bb84ae07f415d45ef884e12f215dc2bb04ae144c294851f0266226c2f74a178eba1e4c3f849e3973a202459c45ef8ea6020403f84d91ef616940dc892d146e293c5258a5306de1cb42f7492d80fa2a5c772808100fe06640cb8f36913704fc8ca45ef8c7a120c3b68499130e12e64cd892c8577095c15d85ef13f50aee12b85130a52147c099875309b20dbc15d85ef1426283c50b872d0c7a1db44c28871126607f424187530972109c511875f113627dc08190d70ac215a451987930fe244bc3588a0b103e289a44dc08100fe06e40838579036e28cc1ed8809141512e6040807f097a12e40818561037227da2f7c07d03fa17bc0b68ef68bdf020403e8eea8577095c28f813303fa11bc2ae82bb102a1ff479e8a331416473c25fc37d1f350aee237855d010201f45178fa31701095e099807f00fa004c00584d9097e0aec4f18e5106e217bc5dc88090ffa2d5455183b1145e2ff428d850700f62de45da805d0c7a03fc8b580d31cae2c0c09583730e9e226c8b6886b0422233c12b82d5040202d25fec3b1145e11bc5cc855d1d252ee672883710ea6020403e8013001613645538c0d102a1ca45ac8bfd0a36141c79c807b16fa2ee402e863d01fe1db44c7886d113a04ac0e18e57146615440c84e57810201f47434bfd973a2ff406c80d5160e0eb45194bfd876211bc2ae8f7a8bdf04cc15d89e31ca212fc00d800b019617bc5538c0d102a1ca45ac8bfd1cae3ce61b8875309b2146c2838b7d1772017431e80ff0eda3a8e77a812897fb006c0058e8a8bdf04cc15d89e31ca212fc00d800b100a20243fe8bfd16aa17bc745c3b101dd17be00d800b0bde395e1d680f08bdf2a8c06583710ea6004c00584d90a36141c03d8b79176a017431e80ff0bde04a444a889d10e221b4499898f0eda1bfc39584bd17c2109c3228bf09ca327bc3fe89f29c9f0ebc07749e38766278a71ec0d3147d2b3618580d90639281e31c863d16e1278e15d84bf02661d4c009800b09b2278c0e185b3140e207c404836b18022a9c4f98acd173a146c283807b16fa2ee431e805d01fe04ac44a8e3d10e21bfc3958933097a) (ReplayFast.packedGroup 6 0x21c4499895b097e2fb421385c30c3617dc894869d0fa6285c60444bf8ca212fa192c1c30e8e13641b8812b112a2274438886d1266263c51385ef0ebe08ec3078721095e2c0c1ba832504dd17be3a985ef147f18943188bd4944f1d4c30a86510bdf1db437f872b17aa17bc5d249e781620c1417246df8f261b7c50b48e9860a02d2433c0b105ca0c148c845c18476183a2a9c6930cba1f3c37b86ed0e321e4c17785c10d910b9609982e511d22d342a9851d17f2202460083bd10cd24b6750889a90cf147c4f390d514c628cc5938a2702ae219c76c80d307722bea433c51f0036002c543455385ca04cc4748b4d010201fc43385b30b4a154c0dc8a2714c6071c03e8ef690cf0b945c8813311d22d34040807d09b224b443381910386078c0f983bb14c6279c57d836901fa1cec06c8b0690cf24b4172813311d22d340658b9109b2390c1dd852b0a52144c57d8bf916e22eb41af873b0ea620242418be91802219c86a8935130e298c51f88f0925b0b9400d800b144e24b47cb8b13877203da496c2e5144e2b6c49683a7164d2bae48683f2925b04cc1728b91125a3b640ab81ed14c52b7e44e839310da241a56dc01b001604ec078492d81aa07f44f348e991d22e441da8a27010201fc00d800b075e03dc57d80db04023e5c2d281b9125a298a474c3b5144e006c005851f0a9e23a2564c2011f2d275e1ec8aea91d30ebc10080ef1f2d170611d8ea4863b0c0420942e587660b9409980b1063a170452390d516b2201447445c1863a0b9409980b10b8223a65a8866b0a3a19848cf45c1863a18541728133016213643a9880516b2170428f89cb06e22b242d689d70c962d1439583b9077a1db456f8a0b130e034c43388e911352b2628f89cb0a9e2b6a543c3b901dd170630a84d91672170459e8103150e15840a2836516252a5e2eb8724950f2ce44eb864b0cae46722e0c50f0ae62cd44eb864b0657107c5a2431d85ca04cc05884d9063a2d443a9880516b21d743c990d5148e0cac38987270e8e1d243a28b3915be2d141b2862b0eda261443889330b821fd44eb834f0c1e10944788b3d0a1e466a478c103090612f22e0c5610ae62a1c59e432ba1aa291c5198b0b0f261d7418e8b5106560d041c087f5139616942d685c1162e18dc721851b16690cae5198b0b0f261d7418e8b5106562cd431b85c10fea275c1a4834f17422a5c5a2854f083e2ce22e0c753010201f426c85a50b5a170450581910776032c56f836511e121ae0de889a8b83020403e81571de10cae28d852913960cac2d285ad1c862c5a195c51b0a521e4c3ae87f5069e2a5c2d9855306550c763ad8b8085cb04cc05884d9103e0b943ae879314660c745c08b2b078621ac28d85290a1e2e544f58bb106d203fc3ac848317321fd44eb834f07d20f9c5338ad103962b2416d87130c1e10942e084bc9733020403e85a50b5a390c8b14ac98eba2e044f58b950f26006c00587f506820d3c54b85b30aa628ac0788ac8952f1e4c5da486b8eba0c745c0879310d608ec54b85b30b5a1fd41a08b99176b1f3c14f918d04dd2e86233801f002617147528725098610d25cccb750e8e1d145474a9790d62dd45198b2b0f261d74233801f0036004c005918314ce2e644b484350fea285c283851309860d243038b9513d61c940e5874915fe03d406c8a96973302047528bdd0c5a0ef451581c702ae3f7a435c9d70b5a15cc2bc886a97030e0c80a486b8026119c21b808100fe2dd45f68bb114ce1884213900f1fe606547ac431d8f260c743a2864b13ae16948d1431d863a149c28d865710d6275e3c9875d08e2119c4eb431d88e211bc233808300fe007c00e801b063a19545ba8bdd09b22a3c28f850713d62ec41b480ff07720ef457f8a2b0e7207445b0c0d3160f1af444d4a8f97ba107c5ca486b8036002c2d285ad07720ef407b9058863b1e4c336873d0a3a1444246831c85cb203440f8133016230243ad83830e7a1e0c335851d15ce2df45ce8257883e2f92099c1330766095c23380b102660ecc43583830eb61cf43c18655003e11c400e8ae70b9a020c03f8a8f0d860f9c11b82e495d708dc17582c895cf1d6c3308782954f1b3c8504a8b8eb64052503c30d079a055c3a9837101fa2a2a434c1430405184634986f682930e040398148826704cc058869705f21bda2f0c49b0e4912c611b82c8826702c453f84670036004c00586510cd210dc553870f0e2a1d1c3e587490a7214bc8618133076a03dc258846f08ce162c57581e71f2d12c6181838107ba2c1a099caa70e8e02c453f86690a7204cc3719152826702c453f8aa70e8e12c438787490f961c9c38887f302660ef44344133896219a429786110a721854182813b096217841f18a07061a0d3c1c0808109b209b40f7821102662bfc5ca8a67238a28aa099c13306671d4c1b28332954f007c238801d0162197432885cd14fe2b9c1a3837b154e12c2573c0b10cd229fc57383530eba1d84258853706062c1e0fd841295cf02c453f8ae7076612c2581c01b00162bde09d80ee95d745cc5154ae7803e11c400e80b10cba19442e68aa7954e2a3e3c987f3151e45c2553c07f010602c403e86e30db60a9454dc26501652a3e3c9846f08ce285c8c787f295070f9c35b823705a529fe3ad83830e7a199c3c14a778cce0cea503cb2b1616))) (q (ReplayFast.packedGroup 6 0x2bec5644b27811a018443fc87f162f264c4394afb82d611bc03e807f0ab62bec2d480b495f711bc0b5855b010201fc0f681b895772b540b58a83071e11bc03e807f1de638dc7698edd1e16156c2ae85b30b5216d478681a3033e2bec040807f0e821e141a2834106f207041c28aba95f707b4571ca4714d620545334adf8b52156a56ac08100fa3ba2568c1571fd92a0e541820108de07d42ad8ac980fa3c2a55dce3d136d2ade041807f13ad2abe3ad852711392aae29687889547018c43bc98310ed0aee15d8a2a8f131d6c1bf86650f1128ee1668a3a951f1d6c3c44a87859208fc35f4a8380fa0e3c7794a7ba3ca268a539c75b21e121b6040808300fe21b2527ce95113509de1c290f084af09dc5a0825713b509de52782771395293e0eb9166948714dc298882f146f1d04513c6671235282e1ee8837082527ee072814c93e7020c03f83d923ad0e4e1868157072527be186839293d7020403f89e7868a0d040db49e393121fec51988311486299c3c7836b13a71ca44e7c3f5137f245448b89bb93421e924c4c3c30792290c5198a6e92b7242c499c9a51345246e3ad83830f0523fe0cf815c91e70d4420948eb932a246a44ec66b22412266087848509a521c607f913a90db0f941648355036d154e49289831105068e03e8f108337068c058807d1e22068c05884d9071e219c4388a33035211bc03e8553155e29cc186878f06ce0fdc487890b13162694475889911fe0e4c0cd89ff02ae28ec8c881ed0ab63cba0cdca3310ce2abc186807d00fe22740cd8a3b03c202d20cdc07d00fe066c05a807d00fe07bc43689be913b01fc7a783b703de078455589bf14761cd418d80fd049204aa2a9c07f05ae154c53d830d0f1e23cc51b893302ae27ec0f789bb06d20fdc487890b1316269447b88ff07220aa41568e41113a0cf2499c081010601fc7a482ad1fd123ce237808300fe07840f6855b11d33dbc1569050913b03f40ab89bb03de27ea438caa305ae2b52436c0b300b604aa433c08300fe40ea3f7c915122e26820d1c07d00fe12fc17281a2897f01f403f80770165068e25f81a30cce1d741c187830e82002c39f833b00fe020c541801b22a61bd407a86b10fde219c55b89cf15c6036479f8faf055a3e92433c41f13be2bcc06c8fc28fdf020c03f8abb16ba2e245c6861b20c23dc415690528bdf262c47544bf8346199c3ae83830f061cfc3a08727067601fc03e88e922a602cc02d80770bde12fc1f5881b23a22de420f8be08bdf273c49989d2897f0fac51984d906d212fc095889d12a223bc2f781f7077d17be5c28acd15dd12fe8c2851103da38aa0d1ca3300fe020c54181a909b201f40d18b2b180a0c343c7838f0bde206c5e484bf11d202cc4f581ed03ee016c1b48a67145603f40ab8adf025517de4d288fe8bdf01fc7b2838f00fe020c5418ad114662cac0d485ef072224044cd890d07ee0da48a989ea8bdf01f41568f108aa7020c03f8f4f200e0ab4805438f80fa01fc172c1c30169068e03f807d034602d213bc1cf136d095e0e581d714ad06a61e183c5155d068e0d181c306d628cc26c807d00fe454c059805b00ee06a44c4898f13162544487889d04ae271c1e183f684af436c09541a98ea61dbc3b586150e521bd45bc86b10c4a2fc20d1c1c306d61d4c03f808315060fac51984d900fa20540d48b2f15aa12fc0f681f7061a0f0c05989ef14d628bc02d91cb02ae04ac44a89a511e622cc47f833d03460adc1c741338162020c03f807d09b204cc1728a7f04ae219c0e185b30b5a080418281fd0166016c03b8b7504ee2cd44e785530ea620241b580fd16d22df40958a83142e1ac444a8ab70d3a2db443882310c32256c10f432b846e0b241a0826e864b0f941644277966a2dd4525880921aa2df212bc2e5026602c403f807d04ae16cc4744257864a02c41728a7f0aa62a3c05882e5064a002c099801b04ae0dc41b5836504ee0cac1da83af01ee3e5c50145538cba453213bc277065712fc4e5427783fe17da12bc3b3026617bc2898761064a020403e82571c863e5c0c88a0b17521e4c2b987f50fde285a12bc32508760b9405884670026095c59c8277086e19448a6832a84ef11c423385530655095e09989e70bde0c9417280b108e2119c404827713c6095c20f8be50aa71d142a946df8ca2170212bc43b08ce004c21b8651229a095a13bc5ad03861d8421d8467002613643c990d50fea285c1a0834f06a21ac421b84d704ee1c544c787cf0dbe21b436d889d04ea016c096812b03ee03f44fb80d5149d279e09985ef0a261d84192843b01620b9423884670026274c2fb89cb101227cc3c985730fea285c1a886b1086e135c38a85531267107c4ef45f78036002c1da80f1159226ca2f7c43b064a02c41728a7f0a6a12fe182915284ef1d4c25f879304ee17bc3b687270e561cb43e78693171117be30a914d147d12fe3a98b9d0e5a1db430a8631169109de3ae86510d6209da192c0b105ca29fc09987470a3e153c4338201064a272c4f58809097e27ca192c13310ce02c41728a7f0e8e153c28d8201064a2cd45ba880916fa12fe3c986970f9d0c96433813309b202c41728a7f0e8e153c28d85070386119c2388013003e10d42a989e703da38ac03f807d0166016c0fb82010b5a0c945d88b5117ba1d641b4812b112a) (q (ReplayFast.packedGroup 6 0x1c927a4c5dd0bae2f242ad85590f6a178279fc19f01193cf628384a89e731f0434d4f118ef216dc42b4f0d87c61e743fc4a978bba2a5a785c2ad21c53bce15c90fe9de3258447a4ee9914e0572772c48509a13b7649088729db300ec07b4ebb8fce1612752d0e101193a5e05e815c9d27081413e4e878c0610ca72bc47b21f139463a585e69c97013c0134c7590e62484216427f855a43ec13f4bada30204aa2ecc03f21f9082610485d897430ae413e4afb8b8a179a503c5f5085d26c60628162934b00fc046499b88ee10d22ecc5d90bfe17324ccc47900aa026213fc2ad04fd2656132807a93270084077498b8c0610da049c007012522e623f88b88e331c645d04983890a433a4c0c761218525fe0e28a0686671cbc199414589be0512310c62122b525f623f8bac9173020c45c467f810619fa478c75911e116363ab858c92d311d44b449778e9e44624b5c4ff18e9087e3ab821e8bf71d5c2fd45fd8eae17f22fcc7570bf112ee3ac84ba92a31d6486b476b8ea61daa3b7c7530edd1da63a987688edb1d4c3b644bd8eb212f23eec7550fb91f7e3aa87de8fb31d543ec47db8eaa1f6a190c30b06410c6e185831a863f0c2c18f4917878642f2484c47b15f5234648b88d0913f245c44f48f7931623da444c98b1111237648488dc910f2424443485b932a216a461c995118524ee4a8893a925f254449748b192a222c24acc97712b1255e4cd897c8183266c0604949933626624a1c99b12ad24064cd8900915b266c45648b3934a22ca4a0c949136124fe4b5894090bf260c42f4925930624fa47dc983124921664c9885891f3264c4a1470d93021c3247bc97f0e190cf647d833c91eb23e419e488991ee0cf2430c8f50679030644480c080132184004485b90b60022431c8630011217e42f800890b321640044e43810201fc0dc4aab908e2aaa13bc75b04ed1e264238788913b1d6c44e432387a60c8a25fc305097d17063af85c08dbf1d7c36f498989162622720c75d228d2b9e1c18ae687df191c1f74e3d8102450a6b1c36f1ac538de3ad91169c571d6c8884e298eb6449a70ac75b2235315e3af911282cb02040b24161810205820b3c08102cd05a604081688873105421c4433882a10ca606c07f21a1026603f80988fe31d743f84c0986d6315a1ccc31107311fe63ae87f88fe71d743f9428781060a1a0b1c08102c5123620b848c8f0f1d6c3c347838eb61e0a3c0c75b0f011fde3ae87f681930c5406447858eb61e12307c75f0c1d30163af90c88c271d7c309460b8ebe182a600c75f218d18363af860c886b105421a45cd88321732107c313041d2ff63b090c484cf1d8413344cf8ec2133a26bc76109ad13463b084d089ab1d8426a420d8106083253fc83b14fd04ce3fd813281631fec0584bf98a1a45025fac661227d2fc63a98e14928f25ac4a34bed88ee11ca5e4c53f179125b64a4896c97d31f4c3544a4788fa14ec2d48a46809b012c026835a95ab020c56a4bd18052047c030487d921221f25dcc04517712f3619e870d21d223d25e4c53d0e4909ae135835a91fb236c45448a3867a245c47e4687932a228a106c68704192f1611082709783105c2394bb9824211140304bb596862d6c4038b529673020c59c4bb18f361fd25d6c7e9058e1b125d4c12100c12e8638e86830c1e1b22269c761090a14242694b9d8ec2134a5ccc72516b2106423946898d121c924afc98b12bd2e562428724972316942508558971b093c87a497d92fa1c325c2c03b02f2031407b4b81820e0f940db4b55862e03da45cc2c30d0a2d52446c9511171019e00c847280cb2654446400180ce00040324b79820e44aa44cc7611131223e4c1888e96eb46b44a64937931624da5b8c6e10ef2213256fc53b15bd2db62398b598d061a043924b55850e005c04c4b51804611ca106c20d050d2d363f386c4969327e40f58a0c968310643924b178d0a11ca469cb1711a522fe4b588be967b234c4c988e096731a14143802508e52cd629d858a9617012405c4afb8a761f9c2d3858a95b70204062914295ab1a141434ac98ec21d742c74abb8ec21d742c24a6f81e20eb407a48a792d6229a3d9c7b30f7e1c92201c403081e0d6a531c3150626009a523c1ad0b0d28ee84b8593211d19fe33f84728b1b08b410f45898b1a118c2c449e388ca11b42c349a38d6a1ab42394989821a134248ac75d07c638a23fac75d0fe90c8e3c687550ffe1a8c3ed413d8312060c255413980fa002c00d807f02d62aec48a832301de04e409e80ae922b2a0c1c7808300fe2b2456d87fb122a2b545238a6b1312299c1fc890b134a268c57d884513c6298c53787550f1a1f6c34e86a314752bee5418ac9071e2aec0b5807d00fe2bea56acadb15922aec56a816b15060e3c03e807f166a2bee7798203026e02ca48acadb15922b545418763167224545238157166a2bec5854b3995b62b2456a8a8314d6055c59a8b2f15f728cc428491595b61fec1c7836b07fa245448b89a10e522bea59ac38f00fa3bcc2d7807d00fe3b4c0cf8f0c95f72b6c571c7fb0f592b6e5648ad51506068c56d8ae302ae2bec5198b0b165e20545954afba2be2bec5aa87fd16b12b6e5648abb02d6002c00d875b15b61e14194874101ed2b6e55d816b15060e3c03e8ef302762b6c28e820295f7202440a8c0c9593) (ReplayFast.packedGroup 6 0xb7c42e88e2a467131491952558cb6054a929c3dd08fa1fda89ac52b1c6d3ebe7bd84a701e1005e00b9135086d25be0158fae8d4f1a9c46ec8dd12dd43d60278436940f011422390f51dba281a928c0551315176e2f185db0e49493e0f680988813103420486f4a49b0d9418f524b861a0f344514b51845a17ee2e185fa8a9302042a4839716a1492633c863f176211ca889d1f1008e444c495524788da1a3c2ae442f808a10ba922c50709a1490e87391aa98af191462b51418a76169c8a052418a7619fa8c4c363231104b60818950824b04b41978124a47f1e343ec523d86ca1daa805c057201548ee1f48168a2c305fc8b0523993221db291bc0a91e3d48d60fd8075029548ce29d84750b0948c6022844100c1010e0218abea45f13ec318876ca45b120c24c522ba2d60c7a914c0a71e3d4896912908a97db10545f64bcd8b862f32913c05508f210d2743c4771d0d48962258ec4a447042c5ce4f6f808a3dba5a8cb5102cd48860de831ea43f0f0c88b521d8cd209c24d2c19f1349486e0c680f2a43313e4396876aa42f153c3a387cea42b14ac13b52138af20fa43fb5127973a449c268521189b213444b54ea5807e3a94031520f888241b2705ce0b241b3b0c22590889bef03a46fb520b9a7e35042728d3c8213109c83d4105821204140134ed9861e0c5476c52038312480a904c30f0622062420687c5077d468e8d1812aa40f175c5e45205821a009a709c28d051e3c7a6fdc607087137de3a7916c8f7b1ef43a5855e9beb1e34640d1b518e31e9c4a489a698df0f1416b822b153d31b66408c6d1bea31bc2728c709beb13b42738dfa98db32046fa8c6d09fe37da640d2051c2631fc27d8c809c27140427e8e12a40b138c27484eb1911480e3e2855ea40321bc38651ff8ac6254289dc2d7045644ea8fec037007602ca445c72f111547ee39a889b0f5a21bc4d051f98bee265a8fbc43f1e25437e3af875d0d7d383e01f80629c1b015c21b4e0b9c16110c2238ebc9c1741b42278eb498ef194c290878691ff3e0c86f88fe92d731dc4b58e0b09ce13847074e0b9c1a13cc709496b89f225ac2768e0aa3eb013403d51f3809e10d213ec047085d024e15682e111c6238488090e1012609f258bc083162d47c625a91ef808e10b28f6c51b08b147ae022842c953f0d9c54f51e9863e3a8409451e5845a187412951e38cd6148470a51e18e561d9a8efc4411d79477602e863d0a023e324a9c89f12a5476607f8363024e225444b91491d1e12ec37f889aa3af151c0b251d3890a14345ce4a9f84aa2a7c1fd51d181fa073409551cf83ca02540df51cd87a61f6a8e5c619043d471e22a804f131546f6397876ca3731e444f751b58f1a1f6a8d5c73306d22b328d4c82907ce1adc72051a58e5a13e409391a39dea1daa8d0c803233f0f241fb519d8e221c542b984d106a21fd28cdc6b10fed465e1e383f6a32b268c3f9519389be254238dc70f0e3612b28c7c72d09f220248aa876aa31b13c43b5518b81fa13e48c4c0d9024d46164598894a3070f1c8bfc81506d61dac8bed1af07ed21963c987f48c7f14ec23d84728beb17d431f8865125145e61f487f8a2ef16c48a051738bf21c2425d517188ca278e4f1858507d21fca8b5d1db11d9459e87889b0a2cb09444a1c9430ba91c2e38584baa2c714ec89f51618a8215624a1c9431195457e2368558a2b71da48aad1af07e945462d38ebaa29b126c24f8f70a29715040b34ebb88f63aea752cea510e5451e3e085b50ab611b434d5143840a216a060c0c110c145063e08556842f081410b513f88fa161a897c2df012244ae87088e096db10545b6512788ea10da892c01500f544862a381bea2371a1472b48d391a6000288cc8d7118a085a5dcc4451771445e4518990972314ec0c58b90a227221c8025103855a0814881809096db11dc5b65111856a02424b4c04f082a114c4b44ff3840a0ab48818f0a91170d943b4415d817a00c47f9888b114205723cac55b0ab21d1c3ca8724a21f11444c550ff817a430a87dc79d21f30f8c3f950f187c2059a875d0fb17413e9615c82052206438a046c029007e3e9443990e101193ba67748008a1d30a0405d838902cd43962d2855684d7043c26a414784c209aa09ac147026a0d6a86ec7450bcd435e20f8b46858b0b14163835aa1a312747b841b3836606d41ad50cf82fa31d6062816697732ee402284b518e9432623e8472891b031c265848ca18f0a5405c50c591ce0c6a861c19702b942f62d8855680a30144029c05306b542ce24184bb093212e449a5059a0b201ea84bc5ab0fe5416613480b4a0a72afc4648254a0a30ae45d090dd01212ea62258ba89f1f10547c7501590e643848024ff3892a3fca807c03722c1402e02c835a811b06540465007817a0372802c19901193fce08e80dc9fd303147efc0371fb3128409f80f09f8719e472bc0811cad3ebe12690f49f4b046c0304fa3846e0b2a4c5c47713153e6e156808e819f081410a80cf10bd3e3e33c8bec9f17029c22e4f898e860de43c2442b896a10aa7c1c19f01213dee077874f01e13dce2da855a885717d42154f718cfa19ec3924f6f896a10b25d0c20517413d96063872481f303e410a4f5997921c9433e847281f30c5c079c0f9001a03ca7a7c95d128617525e0c69b0f6b1f1c3da8bc91782))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1413b8be1102a068c394836b08e201f403f869b06562b141e282d7152612fc5b4886717ca28cc58f82e5254d219e394878d0f4a26748d6876b08921da2195c08300fe0b34433869d17ca0f246fa42779f2e2d140d48bdd06d61be4020807d010601fc1d38b1f04ee2a6c152869707722f64579881f0e5e068c16d8ac5046e0cac164861507ce1da45f2898512664a4a54dc29f03522f747cb8b4506d6084402086f904ee087457992a31d1e24341d38b1f07860ef450f8a9b17b2207c0d183f705b6070c0e38ac518df21b452d4a9b80821be47cb8b4503522f7413b807d00fe2a6c37b427780fa020c5498fd717b21a5c8b482a483533e5c5a286f9008201f400e800b0106006c03f8f8915e606a45398277077a0d0c1a0838313be287c07782c91526089c0698ac5054a0b5c3e68fa883533e5c5a280411f122bcc1af86f9010201f400e800b010601fc5f091e322462a4c11382a518de1e0471b8a8f0e221d044ef926f06860d045c481c307320b248d581a9158a3a3c16b8aea98df2a4c03e800b0026020c03f86150cca1b6c16680b501662b140e1805b00f631bc0fe881b1779478e02086f91f1211c403e801d0016020c03f869b054a089c54d92809f2f01041d591e317ba4a841bf87850e822e24579846f0102002c00d839d07622c7c50f80f70aba036c7cb8f7903d6055c52d51e38df201041d983b123c608048c851e397c211bc03e8bbd0ab6204c7974fd785ba207c0d146f98df22f8417d8b4505ce2b141e282ff17b20bdc54982d5008211c4005846700360ee41de8af3143e456c5ee827723c6277c0778be50d8a034c40686a31fad456e1b386390e5e207c8ad51e3958a0f141158367008211c4233873d14e609dc3c0834113be185472081d10d860fcc329890f16d223344ddc05d04a91be617d8b4505ce2b141e282f715260d9c17f8bd905aa01043d0881907ea243c485890d235a24cc4a492b906462f745f28f8914664a72020c7fb2506010458f8a3317ca0e9c5f084b105f60b9c17f8b45158a2f641e48323135e091c95544b194662f941d38be10f1a01f404182a5073a0e841088b4515e60d7c39a831b071f21bc4dd404180822d14193c07d00fe0bec20680b482731d048f1404187864a0c3fd807d010601045ec82ff054a04e4487821907ee0d7c1b392a484330bfc1c7413980fa4a0c04182ff054a08443fd807f0bde46b409c8bdd06d64a8c57983b9043a2f8454992850e520b5c3b48ac50c4e0b343598bd4827301f4941808305fe0a94108883b17c204e4549821d256504e603e928301060bfc152801d001601fc1229285044e0b5c1938ac524ce1b841664041a5064aa409c890b0bee0f0c48785ef235a12c45f0878f072227bc4868949061a0e243fd92b705aa0bdc1738a93158a0d9c115827b25722f7486c8b890e82010430a9267017f2bcc39a87a480832334128825500561e9c37c87351112010410c80bf10c7231c43152b98e5218e43b452b780fa020c95b82a489631fec03e8083104e2f741b583b915e61cbc445831b0c72084454982f7054904e61e183890ff601f400e800b010601fc95582a5257204e41db8af3044e245c16d8ac507ce12c295cc7fb25560ee48c88af303860d7c1fb52b784224ad41dc882715e62f741af92a2a56b08445f08139076e4ace57992b186be4abe39a831a82730fac50f8139077e0b7410e8a92a5530f0c3fd807d00fe2f9494989af048e4aa495580b4a55b1cd444d52ab85aa0bdc1fa836715254aa63fd8be5252626bc12389a712021b2c1f592a9143e07dc1de8852a553070c1e192a8a50711c494187c30d354aa68dc83f702ae0da452d81e513bd4a4e3c883c3010601fc94987db158a1a7417382cca54b2a4c10e8af2a50701f403f86e9016a4a0c9528bdca54f0dac394878f137e0fda952c6e9010601fc36e82cd158a070c37387fb0f8610245f08b450e520dac1e283f7121a25243d2878f0f1a2c7c5198be4a5071ba4041807f0dba0b34562807d016a070c37387fb108e20bc41d8b4517ca2f841e287550f1a4a9c70a92a515262c7c16b83a525054a9e39387430f4a2bcc4d0835f048e0fda952c30d07122d140e1878724ce385488a835d077e2a4c4ef81e1227603f452d51238cce448a951c72f06354a8641f837f14e525e61238978a53f0e9c5f0529d963e2bcc5f0929b8e6a4a663c787a69703020403f8b80a52f13fc94ac72f24794a4e351880d0f224732948c78f13dd4a3e1f387f6a51b200c945c78d0fb94a26397831b1d2a0fda943c81907f94a1603e8083054a0074005822722d20edc941c139143d4a0600e800b1f12448c113527f8382296a93ec95b232d49ee3b592798f4e49de4a48986a2ff1ca48bf52758b52080a939c7c50ab549c63c887dc9ffb06647fe526f85fe4642936c3750e9a088c8b649cb86da0d9c4e54ab3956607d44ff526b8e86499a934d1bf0255095e0e18e4304ad499e1bc8786a03f0ee42ae4f69919a09427a6d01f1e9a065c7b4501f833e065480f5265882a105c91147eb904e29ca0d7c7eb035e162a931c23b04dd3f6601b91251fb1498610290f2a4bf1f2c39240438a164512020c041008549762ad855908e61f2c3dc849d1681496e2ec82b5225744ac16f525988d61b2292bc38104d93a5e1aa826c91c705b474b485d840a) (q (ReplayFast.packedGroup 6 0x2f745ec8729063226748d6876b0ece0dc41b786150c3e18dc4ef8a9317aa2da411d8079081644b218cc0af033602fc5a2883317ba1ca45198b1f0f1e095e3fd87a6817f02bc5198b1f0f1e0c343d0819b0ff6010426c8471078602fc5de8257158a0c644ef836903ae0fdc8bf890f121624345ee85ef18f225243be8779105e43645ec869b17124adc2858293174a1d6407f913b157e04ac549822900b609ca18cc0bf177a02bc5198b1f0786010426c808100fe119c5ee917f0386073c18c8a5a88cf1e840cd804108de004c23387790a4a14642968557086a2da4195d06f087e424212bc0bf0f420104237801308ce095c328832b13be149428c852d0286155c21a8b6920de110475f432b817e2ef419580af033601045198b1f07861fec26c836907ee1c06489894f0b45194605f8bbd065602bc0cd825700821de45198b1f07861e3c3fd84d90026119c32889df06d20fdc487890d18f2252486c8b890a1614845d2843516d203fc0959017088e4032328cbbd0f42010423784670a4a14645c08557174a296c2c3856520450cae0e181d7039e277c5c08a5a84af02fc05783eb0f42066c8cc8856817f02bc5198b1f0786066c3fd804109b220c438087d917ba243c39491ad0ed502be0578ac5017e2d143d0819b0082219c42988510efa1de412b836706d22a4c4ef823705de0caa12bc8670ca22ef40578ac5017e2d145f2825723420b540e181cf18dd219e0578ac517ca02fc5a283c90f1a066c3fd8041010601fc2db85ab0e02390c52d87d9121624cc3ed928d0d3a15a41668ba505aa141c28985111712277c8c78bdc8fb301040cd85b70e021fec03e807f10cd02be5f280bf168a0f240cd87fb008201f403f80af0b6e1c043ec886796460fd23ecc19b0ff6010426c890f121646b4499832317b221145ee87290ed51c06020836b06d22f7429589de815f066c05f87a110a22ef45a28be50f1a1fec02084d9015e0cbc1b489df0a4a14645c48ba521b247fc207d149132d02be3288bbd081e02fc5a28be504ae468416a80ae8ca3066c05f87a110a22ef45f28b4507920104485865112662e24946850b0ac62e92057c07d00fe070c0eb80af00e6277a12bc19b017e1e844288be5168a0f243c687fb04ae2e241fa865197ca1e340cd87fb121a12fe4a490d884af2ef45f28b450792066c3fd804108de119c2858525174a161412b856307f6256c3ee440f817e2d145f2875503361fec020846f08ce2a4c16b822b06ce103c38087290e662f745c4850b0a4a14745d2858513be095c438440f952602fc5a282d706ce2f941e4878d03361fec4e741a3848e0fd205fcbe50eaa066c3fd804109b2068c56283d3017e0d741bf837d06e6103c1bd89eb17ba277c5798a9314b61ca43b5830b045603f488b41a397ca1e340cd87fb00821364040808300fe2adc1ec8a930346211c1798bdd059a0b24394836f0d3a0d543b5898512661f6c3ec83d50ac249fa0d1c3d905e211c4233808300fe2a1c16640bf97ca1e340cd87fb03462f6419189a712920eac05f41a387a61e343d0819b0ff6010426c808100fe212c4238bbd17ba1ca40d18a9306de1dac4c289330fba15842b3856314b62e941ed8325821e07020d1c19b108e2f744258bbd0ff6010426c83031506068c5798325239a26a48d689370ed61d9c19783710c2a277c195823b147e2da42918517171247fc5d2432b80e609d2192c6a517aa0ace328823b043a09ba0d1c3d30eaa066c3fd804109b2020403f830b06ca48f44c289330fb61f7415985610ace2afc52d80fb07b607020cdc04108e2002c00984670106006c03f81a3016204cc5f0819b17ca1ffc40187fd10022f645a28bdd177a275c1bd8a770cce14ac293851d0a222b14579878313be2da45c480f5174a10d438980d90dbe2f5436486a51f71066e02081a3026602c4041807f14662c7c0cd89d706f60f7456283251506104c2378081010601fc0fa81eb0402287c52d855b02ae3d141568fe4864b01040d180b10602066e02081a302662f840588b4510322f6417c819a834701f403f8ed706560c9443381a3097e01f41568ac513e621b45a28a5b038e3bfa195c32510ce068c25f847100fa020c50f83b7077a0ec45798be1168a0d7c39a89cb055a2b144368a5b125a0c6c10882a506561a6a496c3a5163e0f0c1db8af306be239c74785f7121a24b454d9196864b01f403f83251dad272e03f807d1dad0c96433807d00fe456443381a3097e0ab45628041064a296c0e184d90102454c4ef87df168a0e740fa83ab163e287c5798b0302ae034c7bf47df81fa0da47469196864b020c03f82cd01020c941f28355046e070454985610d3a070c0f581e5168a272c16e8bd90d6e2f941e483f712b61f7a54dc1c3032a31ba496c3a5077a2c7c9488be090cf01f414c8f348df303fc09344bf810601f478344b18bee457213bc5f711cd086607e81a981a624b40914041808201f4041807f0df23e5c5a281a917ba0dac13b8be1102a068c25f82a509622c7c1e18867158a0b3434e8a9b1352243c8da83f717ca08641f38bd905923f5c11b8a9295371be40418f97168a06a45ee827717c22054020807d097e0a94258872906d617bc8d692b50ed22f6430a86f690cf08441b582d705b62a4c5ec821d04324a2457944bf80821be40d48bdd1f2e) (ReplayFast.packedGroup 6 0x43cc10a90a1062e4a044c4911d090a099c07740bb805a422c5dc90750242165424a829d051a40cc8258249040a000443a8879220224fc8798503214212cc94040059d8a019484c829d2066424c06e8fbf0942062c01d8249005a0a348258205000a21d44619101017643bc8798045213e42845199074800b03747df828d209608142508b851ff2062c124802d000243dc031811520ea001407980f907722304462855f1142235447285b1218643cc85181d121420b8c51986d1213d0376124811b0002424c43a88730d0e230c88089cf1ff215040bf80dd05030a3482540dd805a081487990ef2142427c5199075008a43a442c406588fa3b1480c80dd2116048414e90330492000443a9101212601947fc81b102fe477c71e801501320a9c1428e9320950196016908b024240cc124800110ea01944e58fbf00fe0a023e5c48517390a060c59101118640cc1248e711cde00b4146904b040a43cc10a90a1062e1f2c24e84a525062d5483a8281008a056442d47cb831614ec01d8c75162603dc3dc87cb0d023d924e5c49513952d5629d8b5916da18fc22d8a1081bb3b1401680dd212502ee461820510b6085405d8b5481bb40642d28b911f7e046c14e90330492000443a887300ca248406e8ff90362458c25984c523d641d206ed01917223efc08d816d017a037424791e8a51b16c42ad528987ba1fda88ec18b22394a0e29d9283094a2db2942c1970add4a0e29d8b6d0f9631d2940c4350872180c22f527f8aae142c4265271818a06ea88ec98901ee03c41bb911c81f3062c07c482587e21f4c4124b138a7618fc2ae8023162531d60c5855c82f305e463a4f4f8b863d3c2fc526f92c22632933c451086d49464ab895d0b1949361db8226a48b00e422b8994a47b065c0ae489186a20d54165426391220372097c037025e030c078425984c609641ad4fd98e6a3f62155c2a905562182917c457201d48660bd8166956f115c55b4113825e030c089521587be0b2a907c58110a1480e71884411cc939d623c8e74a3ff26240134e6b9cc610fc7355119a23246e480f4e8d9da63a3475a51f7855e1aa280fd07508823b125c2cb8502f2150480f41db87e2165c0ed51e98b4a14ec0c78558a31b05fc302c5410ab9081e3028206a23346348dc8f1f087649441468ec5005a4284831904b055e107414e90330492081488c8e92a11b3b1c225908ca3c7240443051df82fe15040b251d38b62460a8e7c18102c946f684f843f20e946e604d8f1ea34b469421f844d1d69469683984411d8546668fb8f1ca31b3c7c04d918d213d463e1f882e2a31b1134762518ba30615643e58bc8a307156c2af849f1791433e2a090cea2d340b47499046a2b706c4606801502d139d63af876100aa10e2723ce47092a39d28acc5790b0214ca8a9c75f087144ee2429244a1ff1a6c2368556a1cb0c5418881668a0b1d94282502388fa026280ac7110e3a17aa806c761021e0d6a803c7cd03122b7a7f4c1070299194640186509fb30d8c8f44fd785ba456a3efc1cb0fbd3ee640a92a69f2f0dc48d24f7f86c6462a79ac72923053c1e023827e975300b45d4415d82da05724c1c761130506f61b281bc835f16bc0d74eff90224ae276bc72b245d3b4e225920e9d1b10f48ef4e8789b647fa721c72d231937ee1f291ce86670c2c19946218462188218cc4db06310b4e30b82d29bef0d949514c7787924a32637c3cf24e12d4630e8b5098031cbc9264be588ee37ea5f0c74118ed2f762da920297b30d948de458d8c3a16320dac47d036a0f9c04c4bd5907a48525dec3771bed2e9608591d284131a0410449898ec22622573c73f15cd2e260be8fe8970315040bb855a96d30f641684b458f9a2b1242fc85f11052d061948724919f233c35f464b8b8a192c6004b238b52156258fc453201d2b6e0be8ada95e714ec8724ac58a8206042ae4ab7826a01ea54dc13f1fb123fe05e82b511fd2a4e8d68902950f11d42394a5b918a235a51fc4c508a23a1a519c055221d287e01f900493e7105c5a049df807e40545d449cf82da43fa4e5c16d200d256e3a08780925b1b0c36083e90d06244e2bc87f490e3092401f802b00c621b643990e11f35219e24284ce8d8f144c13346c18d8e119436041bda54606f444547d9898e161a3bec10b0a1a0532328c78d08e326fc8d044678e624a62193c73911350c662b2812c85a708c4350821e83371cac31980bf86de1da2057c371243101e61b786390edd010603c8be103361fec02084d9064e2d140578be51466209c58f8bdd017e0dac48791ad0ed61cbc18c40af80f22f8405783a7163d02be2338ac50f22066c3fd8327168a0f2405f890b12661f6c34e85f7237202bc03c8be1010601fc17483bd17b2287c34f815717aa296c11f83e505a5119e3c8819b0ff60c9c5a283c9017e242c49987db121e46b4057807917c2010426c86a317b220ec17c83b917ba2bcc6b1872f0ed502be0cd8327168a1fec03e808300fe02bc58f83c3017e242c2fb893308ce2f943c883910fb61a741668ac505720abc7694467864e2d140578b1f017e243c2f7819b00f22f843e18829256e2f62193c327033502fe1e187d9177a01e45f0819b0ff602fc1fb835f06330ee457940bf80f22f840ea83bd143d02be94f807983361fec02084d9015e02fc5a28833106e))) (q (ReplayFast.packedGroup 6 0x58299ec6330c562a7299dcaa117f618bc5ef443188622e725fecbfd086e135a11ac23904690f9611b809507c93a5e1c0814900e63a5a874c7910bee24cc87482af2399218e1028863042d4ce621e9112a66f233c43246f989da1be211ac235004d17262e48026a66b44c439084aca6671cac3158768a663034c19351078f321fc27fec23705a13f7603f847f220d3d362da87c10abd3d0e7a68fdd1ffa3d0a997c72f24f2222a135c57504d54aa601592a893571c444d5532d820e4cae2bc81baa65319542e053278d3e1b5a4d5c71d0bd91b5e3ed86d712ea26aa992c6352647084c8184ea5833e3a928f8c43d23e14c8624f8af2858f0b1c60647ef90320fd43f78466a3f31e3c3d291f913dd4c7e319821325e9403638e871f09ae0d5430947ad846e40323d4c7a90df61eb298ec62b23c144e63ab8367045a44e21fec3cd22b90fe61fe832d07f14c6e4179312949f0d7c527919ea6331cbc435888aa61b0fd48d7888a947728ec84252ff8492093c8184de79012379a979c36925e505063bb8140840f096c1034fb987863ee2978c37f25fd459e06291668e271cec38950e9879e4bc2246c5430919044e0c290e88097012c089428180aa0a0277fc36f1dfd37ee0838dfaa277043c89d525d831a49723cac46d0f293dbe2228f6e82bb06540ae411b82364c32031c02b0492018a8f4c5d723d14c5e04f80009c1b114470640718d9a01c298ac6bf119e2ec28c7c6d1231d47be016844d049e3a9262bc6b318ad437634990dca27715d489d45538aa647ba989c6b707ce1fca988c285077d4c3e1b0878087cb0f94168500d87ca40326f3c7fd100e379a391c34d0e461342895d12b011d4c360cc8b2697a311140228f6f1dba2f427b9c7c11ee54a363e0928c8b8f171c2f3530b88f61b2436187e70ded4c2600080b2950f10545435307831a156a811c0492045172e11e85cb0c1d4c1607e8501249648e2981c7410a1612142555301913605c445888eea5ff211c32c8782a5fb18e444552fb8a563e2297cc23d004d4bde1bf873f10921e1297ac81503794bce0e591968f030c6c8b582528e270d8c06c831e8c1b19343c08a8f0e260d0c3064e2b8cb238aa928c7570b86494275dc7230e2e129a2e6c67b0b99226629d8ebb11322422978c791072115de2bb857108e50436245810d01914bbe2d89272a5db1d043c252eb830a04ec934c4a101e5019e03f847f00ce30325a6c47b16992cf62288b3ca1e71f345894b3d8c0619d218ac6790c7d0c4e1b1926880e343cc1578b3d05bd01ae189831500e201ac0134b0b96163032974c6990bd9392e03e80351c9547fe4d489370979392e1898315082a392a0bfc17f23fd4b9e20a8313062a00dc7254ed983163b62972c33f069a14a40a852e38e6a1e3c487890b0bde17dc44d89ef01964b860aa8190a3ff150487251e98bba3d6200bc05508f2105403f91e9002e47fa96fc55b2276157296ec74d0e49481e2ee9206a29b118c2ae513f8b6212b24f1c2951e3d13060d8809888cb11942d284c113c543fe2a381b1227d251e2d887c121fe453434d456f832e15bc4e7492788fa49022b5c4b51ede1f4c49389470ad5040604f92da8183040406052db85323c7a90cc0c5243118163d0860488870dbc128442b888610aa353c6a71d25135608584d4928b084c0de456f8d0e25142b752d980663c0296bcf1725ab10f4789523d9dd63bdc76f923d1e354b4e3e68ac50a364b1a968c67d0fe54b3e2d887c110a54b362509176a597084c3198332a593041c0dd52c78f9a456a92fc57509a11ee63dc925ea58b084c19940c7893a031c07852c383061f3487452c18c2e09f258fc04f163d44868908166a57f0edc07a52bd892a3f3a95dc495214d4a0e29d9282a5730d541a1814c964714ec0c28b22a56f11b42ae420b84160a1a266c4cd0b0d4ad65b28318a5573e243c2873f044d0afe15f92aa9c7b0c5471e52b38ebe1d6c33a52ab85820d6a954c24d042d4a9e53987850e821572952c0ff216525461878950a54724cc3ee52818dd64a02950d07708823b2252dca5b042d4a7e1888313050d4a762db845aa14b398c2208e2e9d973b2c225844120f14226838843d210d2bae7478aeaa0ff41fc224843f20f141fe852843d20fd3ab6756843d1d5141ce27c876c964f00fc593506da0e6112421f906ca0e7422421e9072a4e31d6c3ae8854a4cf1d0429291149c1b1bac23b860324e23834933825ea4e31bac9385293910623ec8f85283898a11d42c35179a2f2080a940c7790ced49c623b8603131619d470680590ef60d6c933c2c10fd21b020a0c141094614e2906c5570bc3127c2f051e980aa10d2765cecb087a3ada8adc5410302156a302c17d0c091a26143820d0d1144762a3915aa2330f7c14282ca8187030c93850e98b6612842af50c38312156a503c24f140d3d962cb83f103b938f618780f496ab04fc2508538962706242af495186e60d6a49fd05b087a415243cd20d0892113475e40018002216604e8f1e8b1311f40d6809885c71d843ae8588850311e4933421581fe254207cc315061e03ba06ec285054902ee11b826e80cb1d6c29b40058eb614ca000d11923723c7c831901900ca3b14002802d2132422c5dc812120ea015423c80bb1f7e0a748198249000221d4461910121260a040c5803b040a) (q (ReplayFast.packedGroup 6 0x90483386f30b12312c344900711d134d627f927b1a6a36d407e8b618e5e2d82a1ac7990f361c743a98cc119be306466d8c970616204c27f8a87252a08a411f9435130950e63c5876307660ec41ce8307106e0eaca168dd51ae6330466f8c1919561cbc40984ff01fa189c8338769037a263c1248bac9ae735cc6218c4f18d2189c3978813285f49e43b44d7381fa35cc6da927b902649ea6eac7990f361d4c1d983b1073a20dc1d58dad19ae35b458e8c611baa0c2c069822d0c4e03f4a1792ad09da239c6e593811b261adc94494378afe11caa16d42d1a1135ce27f80d327be50bc40986271ae5506607e93eca153304c6118c1f1842305c10984e50665329e1168231194d369607e924a9a0f507c6834ce981fa25fc9258ce9247135a65528a9121522a2262acd2318aa35a26c3cd4f1b0e3694a0c8cf4950f1ac48cd8a870c2550ce118830b01fa50cc27f8bd9285e26140699435a70232d2a19ccd71b7e034ca18c501285f2f6477a8126a85b345c6998d2d192e30c4a15c627283d50a60818c5e911b0f34186875701fa228c19e8963127a22342fc81a50e12055c6628cc709ce12eaa13c22d0eae16344b1924b01fa040c628861d045a084c39c8f4ea84b4ab4a11c8ef284322c40ba541f8e5e13fc069941d90d62f626ddc61d0b1a25748ea8e8f130a36ec6178d251a3e1caca0dc4ff0ed936ee39c82130635363e88b8bd898ab363c6dd8ccb18aa5066115897ea82f15cc9b754158cb61162a09c6bf047e1b122e5c5cb0c1e10640135053878a08ac1b39052a82319e436d86be973312742528b988f5f1b9c3d7869aa81f00cc10b4a5b8066296c930540d80664fc2778c3631de1502e2988a370a6d01963b08064a8134fe47ee54058aba4adc2349404a4e716d4939460788a6181c87a54079ee61b9c9039146a80b4fe434d518ba306462c24d87b89c431d843af84329c3f10343e18f109bd3387c71088151bd1500e1a28341037d500606d889aa603036c98053ff90264a6a9fec10707d2434a9fdc341068a078c0af81baa57f4afc07853f98a7a11bc23191e8a7ef0dcc1bd8226a7eb0d9498c47bb8f5e1eec4f947c98f6e1f244f953f3849200ac87e53f18ba6085a221c22b05b2110a9f7c2310d4a087a5fec10b17f94fb61e689ef034a4fae4468906a7d30f6c0df51ff89c226b2128c22b05ae0942382c705130a1dac37d86ff23fe1f6a382c93322921f6c38284bca7cf0f148bf53e590661fca9f1c78f072540ee04a903aa7c31b34127925a8c13016430484368d4f0abc35350fd807e383c43fc87f21f90416082814ca55f0c2c1e390e7255d4f7e27f80d3024e3bd494a53dd89e24f6e06d93a290cb209c432527b86e213fc394927aa7b3079c7f453d786d64f560e39196a7a713b49e8c1d122fd4d0639684df2682038c3b54f7f86d61cb40e58f7f1d422b328bec82122f94f3e0e880d509f220548bf83371f2d4f361bf8782a7970dfc42493a697630f745d852d1862a4b442bb406980d202e2238c1d508e145f61b581d522fa390a4abc72d0906255a9e4c52112b54f1e3a083850a4a1e129e2c1d707ed4f0e3a0850b0f094f063898ea123114efe2a28584a77b1bec3828498a77715442dd53b989d64ede07f812a84eb0e0474b8073029208441aa81bd0c2a09d24d6c56907aa4d04945893b13594ed602e8122a7630da444b93b0a7670da44778e8f23024ec648690db02454e461c29390a75f057c9d6c09503714eae3a1837922d9481639585010ed904460889204a753256447653a78e8214743c24399850a0e629d2c4f301fa07348c4522b81fe13840944ed181fe120c06c84bd1da204a2021c741008508e639c82132456094a10dc23904354e8e399889b11de21bc49789a109321c143d3456b8b2615aa9d0c551094d4e7e7378e390536397a9cece67087a398a2b5c4450ad54e6e29093998a36215a9cbc28705492cd623e85a9035a2cd29cac47900aa489c3278438a727187499153918a561e129c7ce6f271b0a8c71c538b9cc6392c71c5389921a0fe256acad505494e1e3128bde8e471c8c21c53859c7e0ab472d53838b020fa408787f50e3e135a9c0c3d101fa2afa82bc57b1761410e6e981571aa52a4e549876c9eaf415c7ab809320854dfe20b855b095d1a3665f90a9196d171e34685c6a6fb1e7c4f9425d869e0974209537b86061974209834f04dd33a69aa872919d14de61ec82f108250bce1ec82f308254dde1838a0aa6eb0dbc27a863d0ed94dce93b9298a6e31d342f6536f87ba1fd29b6c3dd1066104a77dceef1dc605b477d51058f3644129b5c1030aca069445b88b5126e240425d870507254da642586f6a6cf07ec039830101714d9605c91b901694d8e33b90d30cd903262a0853d019101a605a806901314d860ab91f8a6bf07fc425841287270f341c9535d8ace0f549454b7596ea167a9adca210082009a507ca0f1422009a9acc6270c6633ea92cc46124b14d5e35191cc82a301cc0a853558e5a1ccc682535394f61d9a9a8cf03269f0dbc1158252a69b18e405f534b800202da9a4d317016d42a6278881321514d1e21c866f08b94d164af85f8881f103c3d5534388d215629a0c56902594cfe3ad875d10994cf61ed8160a67733443128cda92a31d741ee895082c305840db51218b9e4cf499d4161a242) (ReplayFast.packedGroup 6 0x1ac43978707138e034c0e9889b1ada37446e58e8f0c4e13b44c38bd88e0f1ac438389c79412268a383c72f01a6226c47791810df2372c6b5942b1b9915de1ee8307106e01bc0f5841306fe2cbc1d8839d075636cc6338cdd01a615dc3fa85610af216046e98dcf0b13074c2c1c4e723b115de1ee8307106e01bc0f5841306fe0e7459689eb0f36268c086c7990f3607ac1ee8307106e104c4f592890b0611ca037c3b307620e7418383dd106e0eac2bb806f021a36cc5968d3319ba377c595830b06c6071407e80d3255a239c47791810246016c383871d0f361e644748d990d7a376c358919b150e0d0c12086f31416162415180b291d320dc18386b725121bcc14790c905991c1e98987f31b321ac46ed86bd8eae43b2086c06f060e0f7441b8b2f07660ec41ce83ab06fe282c0e18201021a1c1c39387110e821cfc3fa93130fe6157c07985610d3a271c07e86bd198236b46d78da901aa13cc8598fc51b561dd428a8fcd0c36369a35ec0fd060e0dfc505820107620e7447486bd16ca239c47791d52302087c1188d93274a36425b2c36311362b340698cd28d7b0c1c1bf8a0b03860ec41ce88370c2a1af426c8e2891d30d8c18587571b8e3654566823128691af630e861b11d2487435e49c78e821c9c68b8c971a560d8c069942315991c1e183837f141608040868837279a4bc451386150cca1c1c19c832f01fa345c6848c971a5234bc069805d04711c1e41b837f0f0a13649e686650c2a289c97883071416070c1ee87071ac236d46d38daf06da0174398812b112a225c8ea89490b1a1a749f2878b0f551c1e47486bd0e0e1ce439a8dd88d7b0d8c66886bd1b8123a61b18cab1ade1af606986bd064d1c1e1b1822d00ba04ac3c0889704263a3c66c8dd90437034c956410d86fe20dc1ee810d279a4bc451387850cca19346b884d91b8636c46988cdb1bba375c02e821301a603f47ec410d8e4e1c443a087f30d6237446d88d311b920d8c5668ea1274901be2bb830707ba20dc597839d18ce01bc63286b10c9a4f9438893cc80df20dc1ce830707ba2cbc2bb8c6706fe282c1008c610756313c61883b118320ecc63487350e0e316c086806f0ac215949b78c5f0e224f0c513855f01e631745b28c42821b136427787850e823172037c39d060e0f7441b8b2f0756313c618857718ce0ec460c83b318d21cd41bf8a0b040231843838c5b0eba01bc9e1942911d101be62d8c19138e2724627938f0abe03cc62e80db1f8a3f2c29891d7098e04341ad8b651886199c11a821b00de09c25b2c0db0c523f3432c841f18c523a61bf874127864bc45138c5f18c6310c2138b5116ca44a2383c78909b214542908c5f18ba040c2b280db216515de18383dd106e2cbc1d983b1073a0eac47487f526261fcc2b0869d0d6215dc0e182010e0e313c60c8c69189631946308365102608c45ba8c5b243a310c69a86271ae52dd631284fb16ea222a383c75306e21c1c90e8cd52676330466d8c97286632d266ac37119aa13fc58d80fd1a2e34c46948625283d33561b88dad1a5a37446df80d301fa1894a184b1b86e22d846da8dad0e52204c5ba876a8aef0f7441b8307165e23a43f986ad0d624c4c3fa83b307620e741d5841306ba0dec6ea8707282e464458d8577163229142768cd48e0f1d4c66b8d611a2e33046da8d8d1b6236b407e872904560f443138d3510261c1c88b876899af1d4c1858d5f19be336c64b8cd7195632d4653862710264e044c2888a9abf1cbc185875301a6226c4738d971ae234246af90ed84624e026cbc72f01a6226c473830b0ea643b46988d9704564e02876c72f01a6226c473830b0ea61d8ca16822d0c4e4e04a0f8d929bab1ac434e8c4f1392306463489c718963194621822b0c4e15dc6308d35102635ce381888b24de17e22bbc6ad0aed2cbe0fd90ec91d30e741d588e906ca0dc462748e98f321e6c38e83b307620e7418383dd106e0eac4748201082646441a1837b150e2c6c5978c43189e31944e486271ae613642df85bd25a21fb43794d7393921e6c199821318c61a544d186f2965f1e645978cd51a2e3424698872f01a6189ca0e4cd5838a03f45b08d611b6a1ca466a8db10c4e227c91c4cd595ba049c09580d500ba36a46d3851b0aee16f2597c4d909da16fc2de85730fda2c6496886f29637330460c8cdb192e32ac11686271636136427685bd0ae6335258dc72f06161d4c3b68333130a084c9c08cd9196a1a5435b86f291d31e643cd878b0e3a0ecc1d8839d060e0f7441b83ab163623a4209834306f62a1c5978d351832336c64b81cd287134d669a8c3118ca07246b94d3583a634d2597c30707ba20dc1ce83b107661e2c58d87990e3a1e6c474841306862a1c1bd8cd71a5a31846e881c51ba923a61ce83b107661e2c58d8307106e0eac0e188e9165e36b466b8d2d18c203f45b085011b7e487603b86691d3e4872597c1c30f162cbc66f927b18312cbe3c587110e3e34d46278c690e5e204c9ee87a718ba26742f791ad255a4a5406584d909592c6e58d89c724f62cba474c1c30f321e6c38e875307660ec41ce830707ba20dc1d5943911d237446d68cd71a5a3184543830b0e5e034c114823f1136364ca1ad38111cd23a60e187990f361e2c38e87110e3e1d749c794351a6a319463486b123362a1c409823f047a)))) (q (q (ReplayFast.packedGroup 6 0x85410081c3165e322c3c789db106e0f744d1919525121e642b0847327da15fc0818c7e8a871d049788a27190a084c623406780de014c0ab830707ba20dc1d5839d07620ecc01c8085042a059410081c301fa150c7bb806725121fcc2b0878b27d9019e35b86ad0d6a11cc59c806715823dd41568f368a8720dc1d583b1076601bc042820100720e7402980fd02ae08540e180d31b722bbc3c793ed0ac2268c944405380a60c1c1ee883707560e741d883b300de00e40428215080a08040e18b2f14ae30e468f8d551a8e0d8c069878f0e6a4ab447388ef1d1e17dc8c08987055634541e589ef0866156c52b85e9232910ce26c8127024a03fc02d8d49278614248218d3f0eda18c402e86151a9a2f1468642ab906e0eac1ce83b1076601bc01c8085042a0aaa029c30707ba20dc1d5839d07620ecc0378039010a08540b2840504022cbc1f5848f0abe10cc52b8c391a3e355406a83631f524ab44738e8f0bee014c68a82aba6261e6447440539c920c343ae938f0d960a9c1e5915d055e024c1558fd11e7603ec35a8053013110ce0ab868d18a6036c7bc421582ca080418383dd106e2cbc1f58023002203bc2ad821525121fcc388878b26fe10cc4ee8a59143a2e1c06a91ba886715842ad8011004603bc0b281c30866150c3838a6d1372290406a84f306c64ab4477894f0b391c1e8e28157138a1a3606a8f788a8729444ea8157283110ce4da8b49140a28c450a8363274a036475092ac842b156c008802301de00642308165061a1a7435886b71672303410a84330a8628944da8b49140a28043ab8231079a03f41b191bf2749150e2a1857d81b603544e245439ef23cec7d08fa902ae0ab451e4433842a004401180ef086629b44dc8a510f1e4dfc93d874114d110ce008802301de10cc51289b5140a280450a875704620d8c9bf8da50e821d2c4b18a2d23962882219c55b0022008c07781571ef210cc4e08f451fca0ab47f6443381a62c14574878f26fe49ec3a08b00842b0c344ee8bc314b22bc450e8bcf158603f43ab8231079a0d8c0698097a1ce4ab2042c039060e0f7441b8b2f07660ec41ce83ab0eba4e3c209834306f6025c03e82a3053a021437986f70d6e1ab410a843302ca268c0338023003202dc0778ab70b7a16fc3f6855d13e61d2c2a1457194aa29a427689b88a87150c8008fe120563e440ae8f508a8704347df901902da3fe2219c5711761085641b8307012e0a8c1ee83ab073a0ec41d9806f00720a7414680850dee1bcc35686b70d621a7403e841306fe0dec1ae8345165e10cc32d857d138e11a45d885430a8e18fc2b093490c2a016c22b82150d1a25fc38381c9165635624bfc4ff09ca42a40e48c368d1b27ac543868d284e361462384ed1b111a3670b8c8509da384210ac2150952129c06587270d1a27ac5438ad5284e08b470b8c8512fe33ca56accad1b0a311c6c48d67020607145b04a879a9a36ec686468d8d1a2b54595876d130e3a3c1938c95163630ba346c1c90e0e42a43b68ef523a108565f88a87042a072438390a90d1a33a41188b65845632ba0e4c15703923f6a10acad51656085461e8dbb18552cae6878dbb1ab50856395876d130a452458d8c9d042a326a58dcd07283e36ec62a4ad5994234846ac941f18752a1e0798bf113d62a1c56a8dbb1a992b5611694271c2e33a46424a87995a3fec80e816d1f8927ae70d8d87190d271e35a86ad0d6e0f74183883708260dfc1bd8343068a2cbc3ae938f02ca161c2ad89a300ce4dbc0118019082e02dc38880ef156e12b451d92111e8629622bec6ad0d6e415c4d18bed00ce105c5ce8457016d10ce18388370de61ab435b807d07ba104c1bd8b2f0866415c4d18067003201ec05b4433906e0c1c37b83dd08260dfc1bd86f30d6219cc35a86ad00fa2cbc6368537086615f42348bb10c7e4d2404d902b20d241e48278ff31ecd15f635a88370b0e26ac9b7410d93fa28141098a20812f0f74183883708260d0c01c80b9016a025c94486f320460a3c16540978d6e2c2a01cc3b1073a20dc1ee830703d6104c1a289eb012e00e40b093e9004615f44d14039812e1adc35881eb07ba0c1c41b841313d60dfc1bd835d068a01bc59783b307620e741d5810d0fea15f42bc8581223a2fc401c86b70d620c344d1855b00460044077871d144a27f450c89b5140228746538a050c4e139c07f83cb1b1d1c7677d858985464c5a01cc3dd106e0c1c1d583b1165e07ac2098345012e04343fa85810af215f42b089eb06fe268c58089ed145a2f2c5d980d30b11003e007803915a91c1e6808cb119fa329c66685778e72084c3c0410d8d6a1ab43f685490375025e0f583dd060e20dc20989eb06fe0dec1a18b2f07660ec41ce83ab25121fcc909810d0ac215f42c087110e3a1e640118011150e059c077855b26fe14cc4b58097160227b45168c0717662e5c06987352549025e6b486f30d2a0a8c77d8a0514424d64962406f8aee01bc0f583dd060e20dc20989eb06f60d741a28b2f07660ec41ce83ab0e0e1e644e381bf0376025c2a449c7860e0f7441b806f03d6104c4f583430e3a1e6c3cc8a870aee0dec1ae8b2f07620e741d585790fda043453e8b1d164a272456e942b14111c1e3fa87f30afa15e42c087071392268a383c5610e0e33046d68dab09fe074c07f8b1a8e0f) (q (ReplayFast.packedGroup 6 0x4a6493b8768835318541b2941f0e5e1d749c78157260205cc9f1839318f61e2c3fa87f30d6a1b6c0d48b950b0d05ce0b9890680970f7441b83ab073a0ecc0e18405003a1d749c7804d0762081c0254173916205ca104cc2f24f6349a103d2450756156c10382090d6a1b6c59c82a4841320dc1ee875d271e4a243f9871f0f32103c257857f160611ca103c457106e0f7429c8531144e455c4d1919525121e64a1b404b87620e7420283b307ba20dc1d5878500961a4436d855b25121fcc88f8f2512d615fc2398aff09fe270a025c75d271e013437986ad0d6a471c0d4804b06b6082c10382a48097082438f87ed1476133c589804b064108263ae87f5099a1c920d4c20d086d007630a805b0eba4e3c38a87270e221fd43f985610d3a1ac435a86db238e161c00785cd01f61f6400e81a904121a341b8860c8d1b30bc3468c58841336f43468d2483534e3c891866523e9007600e83630351007638388e907960074118836506c225fc0ab8209034a1c0c9a288b692ff30fc8918c2a91d330b43468c4c915f1e3c9f64707991e30f4346c78f0413055c9f6401d87960c343ab82311146222455f89631206239c2fc831b0e0608441c882790549002e18383dd106e0eac1ce83b1076601bc01c8085042a2cbc1f5800b003a082434689b313451a3639383630d6e1ac418689a3145e2acc4fb8a230f1e1af44cb87aa8c1b13fc89e941a8b9b051c5ce845723e9014602880988413280c4d1412d86e20db46668ca90eea448a00ec83707560e741d883b300de00e40428215001610cc35b86b1040200749b7878b025a08244d1459d8b3a0dc41b68ccd144e32a22cec757046236944b185f9043e1bf4664843125e233322a1c05d0aed10c61e6830d0ea613fc409876d20ce26142fb938105520e4215dc757061a30a460a8c11184e0ff41e5823106ca478a104c085007201bc186830707ba20dc59783b307620eac1f580831366280c55989f714460a941b1843104221af4862412d8d6220dc34a86db13464f345018a2f144628ac15d80410c324cba00ec30707560e741d883b300de00e40428215001610cc35a86ad0d6e1ac4100875d271e1fb42c3812d090a1c9410682090d2a173400e89a284130824152443380fa268a104c209261504b601c80850402002c029830707ba20dc1d5839d07620ecc037821503862cbc0968433134510de10482a48867020c03e89b3140627dc50982a501fa13cc10893c0825b157c35888370d2a1b6c4d193cd0082288c51582bb0c3242e2005c053060e0f7441b83ab073a0ec41d9806f0072021410a8405165e1d749c792890fe6158438f87110f161e6400589b31852305c60887350de61bd4151900708e615fc23e8c1f016601342078c1d09b604b2005c3dd106e1fcc3cc878b0e221c7c944856100a60c1c1d5839d07620ecc0378039010a0854202875d271e002c64a8ccf14061bcc37a86950546401c66484730e6215fc23e82b7198a02cc026812d1986103e25784a70096051c917412d881e04b2005c307106e0f741d583b1010a10141ce83b300de00e410a805325121fcc38f87110f3210cc21b8431001510de2b081c3196627fc379900708e615fc15b8cb923b2032c06c84af196d10ce1d5839d07620ecc0378039010a08548bd88e888631ce439a872f19fe4bc4682400b87ba20dc3f987990f161c4438f92890ac2014c18383ab073a0ec41d9806f0072021410a84050402070c59784310036002c54189f701de156c07e8433112a4e942578a1288670f2c2fb88b307220ab40d3443186c615840e186f30dea0a8c80384730afe11f4059805b056e10c409591d101fe3272218c61506c6225444b889f1d1e2644566889b17b2032c2578ce71936193402c42b789b213fc273878519dd016607e83cb061a17dc45986bd0722069c67682b70eb24e02029c30707ba20dc1d5839d07620ecc0378039010a085410081c3061a2cbc0298a1b1842327c67c8cc7055603f41b18cbb00b2032c06c8ce508621364219805b0256225435e8cf50d62466c3f986f30e3e1c4480384ae88670ec4042820100a6286c1d9830707ba20dc1d5839d00de00e410a843325121fcc3cc86f3054611cc23e80b28867286c4d1443194364654190c55b0bd101661b183cd01fa0c3403388e711de3a3c2fb88b30d7a46041fe8cf5024e1ac48cd84d90c1a158467b81a70ea60adc4304053810a101410081c3007201bc186830707ba20dc59783b307620e741d5875d271e014c06580f30642295c61c8d1f1aaa0aac1b1873500ce1e3c68a88e711de3a3c1e585f72302261c4f7843325da410c37c8d49090a150c07d835b09a22e742bf8059133210c469f84370a02434c092805d1a1910c60798485173a016490e843123fa264c1214543824e1d4c28088611a7e08ac90e8d0c86430c1c1ee8837165e0eac02980cb010a08040e1806f0766055c1908c8b1b7203f42a188af02dd150e1b185ef18f2226c99881270e5e386426c8e2b1c390c860378157060e0f7441b8b2f07560ec402980f30196021410093e3120617bc2ce8c530e6a4ab419083650a8632222cec5ef00de1e3c41b83ab0762032c1ce83b30072021410a8201038603f49f685612512019c57789a280cf0d8c956405380ce01bc0298157060e0f7441b83ab073a0ec41d98039010a) (ReplayFast.packedGroup 6 0x1bfc3b5401d860e0f7441b83ab07622cbc01c8085038608040058bb10af6158400480cb003a012c64f8c9d1822160c64a404b876220dc0058bb10af60f743cd87f30d6200741038307165e0eac00480f301964c4c2b08085080a08040e1806f061a0ecc1e6804b1852305c60a8c25183e04b41188103012d012e025878f009a331c6598cc509ce01641b8836d199a32a497685211485016607e80591d5d01363c7836300ce239c02c8cbb0b0632e2025ccf9199e160c678401d860e0f7441b8b2f07560ec400480f30196002c5d885610766021456f84050402070c01c806f073a012c00e83cd02ae03f40d288b5115a05ba00ec837176215842bd83ab003a355469385831a9500769c7875d07ba118c41b8bb10af61e6c3f986b1009a4c4c00e856107561b2c1f5878f0126022c6918d1d0412349497685210e8234648828427041a3d5a049d42300cd012e18383dd106e2cbc1d583b1001203cc065800b176215842bd8085038600e403783b30126012c620942506ca0d8461f8a371855014e94881711162241a025c009019620dc0058bb10ac215ec04281c300de0c1c1ee8b2f07660f340ab816f115617dc45993e3034a040c6414041884e3ada004d38f0eba0f7404284050016118c41b8bb10af61e6c3f986b1009a00e4989801d0ac20ec41d98adf0a8e08040e1806f060e2cbc1d5804100b6029c00480530126012c61c8c41187a30dc7978813187e3ef406d8f15186a109c97685211865024e6288c2f02061a32029c0530116024c06a804b1a4634746938d1b09ce1e3c93d8f251e2a349421385211a31024e77781571a3a344469384e7079604947d48f3b01262252045cd1f1b72055c07e88ae80a70c34069836300a6022c1e580bd1a9235546a7875901fe019c11890e6817b0f2c06985831a96019c7d48f3b11ce024e15684b0811734542c18d1280a70d8c06983cd02ae03f40d29185024500261ee883700161e6c3f986b126262ec42b0857b010a08040e1803900de0c341838b2f07660ec41d58207001232cc65d8c15192632fc65e8cb906c603f41e6878f09ce4fb48ec91d102b6035c44a88b322922afc0d39129045e08cc42f90e280130f7441b800b0f361fcc3588bb10ac215ec0428201038600e40378307165e0ecc1d883ab0012328c6658d0319ea309467683630f1e139c02c80bc801301bc1e583b1106e002c5d8857b07ba1e6c3f986b1040e158404284050402070c01c830d060e2cbc1d983ab0462014c0498c211852305c60f8735020604b455f886111120cf44738901116e24ec956831b07fa069c18c8205005e022c948815b04c60022096c30707ba20dc59783b10756305c0058bb10af60214100836506c206a46138c1302ca38a2049c093198e3314273812d06e20db46668ca92246059690e940a825b1af405ec89523a1024e07e83630d7a2254095812309b203640498ceb19ca13b49768cf68127139c27f82b719c61d046774053993e32746088c9509ce03fc1894041a71e1d741ee8085080a002c2318837176215ec3cd87f30d62013434e8039262600742b083b107662b7c2a3846d0402070c037830d060e2cbc1d586cb07d602cc151829d051a4c2c020805301260e2c0968c9f193a30446518c951926139c07f823106c609ec8ec800f017a035c2148ee8825b0e341c582070c2a0c1c0ad8165025a332c6818cf5184a0d8c39a80590862239c680831b0cb2199c67d8213195d04b630a830d060e08c40968c17183e040c0d488a312c617f410f84271846420c60d41a986ca0d846138667182504b611886150352333c663859d025a22320d4c0fd046209ec18683630d7a369444488c911ce258c49e88b70bfa17e410f81a70dfa1c2402382ad11360c6c06b886310b609544dd8923023e12ec2164165840e32cc65d8c15197a32e41b184e701fa06a46d28963127a45ca049c207061a024c1e681651966305465f8cbd06c603f41fe8903111206a6114826d194d059604982070c2a05946148c17184a307c1fe82310206240c15d895f0cb2087c61141658c2a06a46678cc719961e3c2ce812d02c9081e3ab875919d906a61b180fd079a185418681651a0633d43c7873508620ff468089030cce2d94444416581fa0f3418682311b4a21844b189010bf21c0c1c84093861a32746088ca3192a324c652875901fe0d8c11883cb23c64572029c157208e41740498f5c809b402c21c40419fc23fac7f88f411fe63f8a007c759067a24ec894400b801645ec155400b860e20dc04283ab073a0ec41d9806f007208540078405001602cc00ec83707ba1d749c780510d6a494a007c2a308661bca005c00b00a60c1c1ee883707560e741d883b300de00e4042821502ca080459780a7001e102437b86b10d6a1a542ad89a3008200740258a6714d626dc3c7927a803b0f749e68e290e221fd42c38ecd0a2a0074025c1571ddd0076525861b14bd003e04280a70eba0f74202938f009a002c0298307106e0eac1ce83b1076601bc01c82150402070c597801d0096003c0d482070f0906a60e181a900b610dc0ab84cd1922388c1b187390431003e9c786950cba420c379800f23e908662bf8219192115fe0ab84cd82e64f8a21bc1c30352357461f878f0e6a0d8c069889b10de0c864d087aa835318541b2872f283e06a462088130417))) (q (ReplayFast.packedGroup 6 0x26344c880cb01a6036c8ed824718e637cc9ea851f1a8a09cc0f48d8302963fa4049805b06860d04700869502a61914701822d04aa0b5416b8da31bf602544f3823305a101be70380d719c20384704814f1c0a378c40a872906d6185411a8d45040e38041048e8f121a261c94a84d904f6360c17c827300de2f14639805b03a24eca13dc36b0c4e380c62b8da305ae02f2104c31b04220822103c3171c0e378c40a872901ae0dac0498d83040e4a544c38e8f2802226c6f980d304e6147c639420789b201bc63993cf09da081c6f9406f870201ba139c0cb01a631cc0f483811fd108d630a8e0701ae33840708e09029e381418b8de3102a1ca41b593d7121e17bc18d889b0422034c63982091c02024c30c8d831c060be41c09262841318540b8c69502a5053e6f188150e520dac0b88d45038e0f1c9eb8f351fae243c26c8d830bde46b418d889b2666222c10880cb01a6380430a861f18e6380c1c0814f04761714325860f041209ca0b8c81506d605c46f980db23f505c640a872906d644ec6fc81711dfe4ccc44592951b06380430a861f09b213b41108e0318e608ec2e2864b0c1e07a4899820988ee47ca0b8c36b131a261c8ed8e8f1136032c0698c7303d2147c0a58fe900b60e046c182dd0c7209ea070cce101ae381c6f1836b01c2381440f823502e237cc10483b91b6e4c6444580d3132231cc12381e927aa35120b8c235103e0dac3968769130e3a3ca008170846b18ac11a87451c0108266f18e071c0a207c06b836b0e8e08241dc8db7046a4c6444580cb01a626344c88c7323b6091c0a593d500b635147f483811b060b7413dcfd7066a095211ac6150c7218ac30f8d831c02380c110869915f508261b5851f18e607441048171877236da070cce101ae381c6f1836b10821a5c1dc8db702e237cc2a79217074e371411a85bf0a3e038410442358f16381c6db872f01ae378c1b581c3041217a4065889b11ce17dc1c981ed1a89082626c851f0a0e31cc6fc80ff16c105c67038de301ae0ee46db872f19c20daca008e8f130e0e9c10481710ed9082634b88410c2a3b6a0b8cdc5077236dc3978ce106d6500447788b101b621041048d45038e055c0b8420989be082210ac4d909f2137c6398df90aea099a104cdf909b213e42ba8c7303d216f2070c1d118e5035e06b8db70772381c06b8db701c2261c4a48de31bfa2084704872903bf0e8494c8dc481db0e846e240e19bc637f4410836b16fe2df47218df303be31cc27f81d70ed61dbc39586151c0208246c1926d06ea088c06580e101da08d4139826f00b60b5409291b707f108261b5876b0e5638043948e090ede185403c86271c0a380c2e2822521b9077e6f1836b1bfa20840ef82091b05077e6f1836b1042390c6f980e924da3804395876b09b21394073c14f1bf1035e7038de31bfa20841b581df01ae390c6f940d79c0e37f46f1882103be4a542728df90ec2136410a8c730e5e0dac2428bf9174a11d406b80e71b06053c06580e51136338474781d52711053e039814e81cf381c44586150e5e0c5c1b58b7f16fa024c97e86271c023814701874b0b8a4e3c62b87251b46151405e890f0bde0c6c10885c708e5035e7038de31bfa0854639882103be4a542728df911161cbc1b5827b1d1e21bc48689a101ae075467080e71c124a64106427b85aa18545bf831b1136084412580cb1b060e04931898281af0b546f1821518e620841b5919707ee35141e083c50786368c6e2831103ca025406b834304c70a1416441df9c0e378c6fe821518e61cbc410836b130e264474782471136032c0ef8ce103aa4f541fc83f71a8a0f041e283c31b46371408382d516fe07940a480951bf6360c0db82dd1c0a0a1416682338d5e395a0efc991048e381c10a8c7310420dac0ef80bd219a0fe41fa89171b4635140e183c11b8a0866083821883bf381c1b5872f130e3a3c44d80cb1322091c10a8c7310420b540ef81c3039e351413a8d8305ae368c04a822f810e02d20efd19707ee35141e083c50786077c0838da31b8a08660af8095036d0856397882106d64a5c0eb898713223a3c123889b07ee034c1e18ce1041b0e946e240e7a52e390c94a8c731be6136427280e50aaa1d1c07342099c86066c6f98e01044a2ef2103d13b1bf106a607f93c082cb1cd41af91ab02c9069619d85b724d505be4228a7682cb500463981f319c1056e1db83b919c24f8c704415191361bec1c9412d876e38246f18dc51c0a20642a88db70e6a04b470381510c2a187c3158e031c0217141108e5107860a8c7dc91f903864b820a8c3c31032222c4c285f7252207dc04392e0825b1e3c18687410a3a4c0c5fa8e15095637e4700865509021d642338e03133a170c47b410b8322026c0db40e7895612146fc40df880e1fec41f8e090e6a0ec41ce8ce11b8a4a644ce89970bde17dc956940127c6032c0698df31a8a31cc29293d881af0d945bf8b7d252a390c26c84ff09ca37cc6398df90efa2e943b0810b090a039c06f900b06b64be489340bd878a0fd2049ce071b6e4c7c70482130c661cac1b7831b037a23b43fd881f23b6381402682511c06368c35982e901171a5c379406f820e07940a84059845a095201cc1030aca20849eb836b09ca243c8d68937007101361b385c304261ce418d804b91da25642ea40398976) (q (ReplayFast.packedGroup 6 0x45ba501c747094d27fe26f8ba293ef009400885df044d27ae04481a693cf0dc490249db9816200c60349c787d239024e1c4b1133e20544019213181526de2588b5716a61ff44098b5b24262d0a4d9c46b0cce198434d49839346260c55249a3953a0dec5a7499f902a206c5e5499393da20544e6498390222a824bfc6b10c1525ae20c84151696170454049538402104a483c6350c7a2f7a480c419082a2f5c2e08a9491e714442b984ce8fb32fbc3158bd68aff15fc3ec8bfa91db185c30e8a9c91d31d743c989f2916b2d4c30c8b46915f11ac23082b706f60bcc364485d90ba4e1c5b5485d8c362172456cb5f0c362e2a455c6270c522dda446c20102a121ae20a807708b9218e5bb8b7b0ffa2dfa129c25315691c5638a8aa490bf1cfc2f5485d8c322dda3f6cbfb17d61f663138a9c8efb2b3c569881115ad1d7e19f87170f051c865bb863915091c263848bf28e2b2a0440a8aa08e132fbc40a8b4a8e0f4694381cb3716ee20545bd468d8d1a300c5fd8809169d1bee54e821315f917a62f48bff17f620545a746af8d5e2f2c5e78811178d1ad65188a29102228b2357c6af17fe207460346af902e204c5fd46ad96ce2dec40b8b728d1b1a34406881f18151a46348880d1032303a348cc0310062ffa346cb5b100a2d4a325c05d13e117a62f48b5710222d4a2f4c81f1032301a2f3c81f179517361bd937889c7173427d84e3176517365bb84e516c517264e884ff16ed05ee2348011004648640bd83a101ed171e0d883368b3b004400c9058866f11a419b458388d211842c585830b1d10c62188a5903ae29222c1c51324c915fe30f8623154115ee11d8612899b1d2411344b19e460a8c85144aba1ae2cea240c55101ca10de28f84a888672f6c54a863917bd10c60e681cb168510b623584610ebe0d4c1ab875d05921b22214cb6709b613cc204cb6324ca2742203c72d0ecd10165c38b9707fb105c20a84ff09ca27549118b82879b1d142f2439f8022105c01181371f5d048e07e81cb02450e3607f837109da3a8c3b5438b868a23ca1adc58f0b16141c5ce4081810215047c743398b3e254c09243378046058c1d28168835f1f8c2d68545035e4efc263851504b247d2198c4190b910cb637d87dc863b170c4af88f70662087a189c5631266452494583371d0d0be64c3894915c50bae394878d0f4d0aee06c8066856f0dec1818a0a856750040e38aea855746bc05e427b86e2034c397886b252d09ce3a5933484a72b5c40a8ad2846b1ca48bf876b066e44f2119d38f0a361d2c5b694148447041c1f485790376245486785ba842b034c44d88ef1d1e460448690db024d08361b18739042618d418f823911de0ce48c093b484171cb4839420981fe13b48d9420781fa0f1c55f415b86da1cac319941a81db0db4129916b0e25037e39488130ed501ae06f80ed00d631cc1bf83b307620e741d58e0919c237146db80d300ce239c2fb93e31a8a0f6c8d8415187b20bac20940df82b601ac639836301bd03b6103806b18e607ac6a281f519c203b426c81c301fa0ebc1cf8db71b8a0d8c0698127112a225c2fb8e8f02a1081e0358c7303d6351407e82011bfa07d467080ed09b2070c70481651b6e0e6c6e283cd02ae014c9b580d51bf2142c6f9416586c6034c39a8b0681db0dfc076840d0f0901ae0fd806b02b70eac6db406b80d6360c1b080df00d6360c1b0816501da0dfc3c293c709b214646f98df90e763f4c44d406b82b601ac06f415b81da077c702815b1bfa0dfc9e68785278e2b9c32a85191be638047018df9063a0f641ed8da31a8a4ad4169406b82ca20fc70487350ff603b45bf8b7d0802081c6a2806b09b214642928df91be6120c24c892f133e4a6c1ce8dc480d7041c3ad911516f201ac0a34207907e38243fd832d0e6a0ec41ce8ce126c237120b2c0cb02ca14940a5820700e6360a103c165278e0d8406f41df908e289a0b2cdf301b60ec4670415b90924e420a7c31b27524302096c7fb0f51045e40c82dd07e903b639f8e010e8210846f940e789c203fc8c440d7821e497a049c2fd0ded01be0378093077a3822049c09301da36dc0378e071bc6083440a878f265d024e70380ed1b6e1cbc03780d71bc60e941de8dc51c121e3c40a80e7012618e47008e05137e09ea073cde3077a382440a83a51b8a039c43789a12535039e1d28dc5077a38246c180e71bc61cbc1b5831b1136032c0a78df3025a1b2c254881507860c2c1b5875309b2147c94a917f18e626144c881170bee091c55f915d07ea0aa442e414f8e5e378c1b5889b0196360c40a8165159a31cc0a784d9252a261c4a4929a829f01cc0a540e79bc62054397836b031a154494d8df3133a17bc8d68acd252a31cc26c84df01cd03b61db806e81c3078c04a80b480df035c7038de306d603847048729102a01bc6db80ed1c0a0e846e2820b0c2a18e4315861f1b063804701837504461d3411d85c504de0a642f340ed902a1ca4670836b029e1da43b5815b18e64f3c2768df31bf244ec6a293d7121617dc9f180ec82b718543948377040e38043a682250d2a077c2f38bbd132e0e843908df30bee371410a815b1a89081e0cd86191b06380c17c82b2829f205439489871292077a037ce071bc6038470488150e52338406b836b16fe0c5c0a78e0500de4bd43b493190422) (ReplayFast.packedGroup 6 0x47020e3c16b0962206c0ba88b1133e276c5bc83eb0bd2032c40a841503d229a40e38913078e03a45d28b010e0e2ecc185835f255a2cb43ac810311ce3a3c3ce8915157e22cc48693130ac2069c1f982b104a5244e0e380cb02d6004401180f716fa2cb41e1805382ae014a458c16b0022008c45893c701ee3e2497d852d18562d9a458c0cb02d612c420c8011082e008c0778f7b01e23e2426c851d0a42142c5118bf513ba502c5d191750c9a0da40e88a910eb203fc58e8bc3045a049c18683c3237d05d60b58011004605d4458833b182122c60ba80cb096220541f58419082e17a44cf89db12fe1c243ab87810cd61364251851f0a0e45d44f68bb3165a0da40e880ff061a0f0c09388950bee2afc9f1823114d2094c35b89c28f031d5c0b584b1133e276c5bc83eb0bd2032c40a8419082e12948ba8b2d061a0f0c38380e913da0da40e8805302ae29a44e1913b0d6e2ecc12980ff0462508419e4707819605ac0088023160203bc1af92ad11ce17dc9f18a6903d30fa40f4932c8cd71d5c25889db133e0fac2f48815082e129c88f874f233a4c4c5808bb304a60c2c1af92ad078a08c44738abf020629a421bc3e9122505d60b584b107d611a40088023082a157407b80f10676267c0ba907f08b21c0a0bac415027e14a438340e782d611a421b80e70cd612c44cf881514d605d460f8b0082eb05ac258899f13b62de41f585e9102a106420b841506160d7c95688e702ea264c5d2851f176612b43ac87110e964c4c5ef8253078a1e0438a86df07021c2460e8231157d05d61af92ad11de22c40e8817494d730842548f3d1602136428f8bb313da074407f81648cd71574771827f882a3ed4151828d053a0a5c98b8fa11f2a3ea47f98f3a81cf10dc0b584b1103200940088c0d1846039c13f865f0cca19ac5ed822715fa472454e427f984605ac60683eb14d610547da8ee31d3a0efc151828d052e4c5c02283891f423ea413f8f3a94d705ac6068c190962206c40c8011003230b45b98b670cce3b8c03d80a714d530b6258881b1032004400c8c2700f630ac0fe8a6a985712c45fa8b870cb230a620f8bbe984f2b9c3338c2597b6107c5c940e7886e308c0b58c0d183210546128b0301ce3f3421f8fb0984b308c0b58c0d0962206c1f58fcd184a0efa581c415160530962588419082e288c8ba873f177e174c7e7829f1f29039e258881b16ce2b945af8b7f226a0d7c95688f313a223bc5b181d12302039a611c16b181a2ed4771443782d610dc6118c0d176a3c62611c16b096220541f58415133e276c5bc8c1f18422e5c24a80d51326308c3a68bdf083e1c0c294845b0b7e029c7924c2386ee267c8b6829d03fa3bea610c4170e9e12ba60fc16b0962267c4ed8b7907d617a42348419082e10542ae874f22ea12b459685b30b4a147c28d89ed0e0607447ed8ef702ae29a490981b9262e026c36d91a4886f05ac258881507d611a420c8417082a10dc2ad855d181a17a44ed8b0116f20c2c1af873501a6264c5d2851f176612b43ac87110e964c4c5ef8253078a1e0438a86df07021c241188c1d157e228c473899712c64ac42e987ab043e1e3c34e90f91659307607d8103029a07a45344781878a1d641af830b042608ac16b92b111ce3a3c55f890d01f6040c1f98a6903860fa4995443782d612c440d8819086e306460d878115f72bc406d8b868f0315f420a8b07272214ac89a87270e7e448c30a864d0f02125406d8afb20f11e0620a8b8b15d22d7c5448b8f06be3b2c109822d00b61e0221bc81507d6267c58080d301b6264c21b8b968afb15f457480d313a9306e5c980db15f93066543851d0951305e5118b5b16ae20045a14c1596722d6c4058b4e982703dc608d3c701dd303623484170ab615743a0851d09590726011816b08d2059c5988bcf039229b25facbf517fe208c5e74bf59032206c5e34bb5853a4eaa5b2cb6517692f1628f8976972b11ac01286e30d6e4e5a5bec419082e0ca48ba4b7988d2008c0b38a5702c5276e4ed88151012303a5baca4101b629425b6c4190e7e19642f24b399672208c4068bd28bcf2db42f38bc696db208c4108bfa96cb2d945e9880917952d96410880f18152d86548882115412ce6601880f178d2cae32e815296372efc4108bde960f10543328b038a4e116257fc02500221964333924c91e7105c20a88f295f7105c20a8af116122be4572842711e62bb2577d21314d92bae20c873f0bd92b8e25884690022105c011855b1462157440a8a2d0a3a4f1c7c4874115ab03bc2564ac197f6300c3fe8bfe956f201c5fd4ab3978e28a46018b2914ca27a40ab80fd0ace4fb2543c4690e824dfa541c4b10022008c07780f703fe4f1c35744cd804a00443a284cc94d714ac2df4a6782ae07147ed4a5f803a28da52bc5791229292e008802301de147c07b497f883210544bf4a43954a2dec5f19325160910ce89084328fdb106420a834306f6183c3f64a3b854602d251bca3714762f4c3fe8bce9477201c4098c0e946f301c605880117951ace20c84150d663012517cb570962105c20a85e9169e0fbc40b87ff16962d0c5ad842711e62cfa515ca2b0bd2197c5b94a2b8cb61964381464b8c962dea511ca23181e203c5e74a239036200c5e9499f933e301c4108bce943711ac20c869b053e217a509c0110032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc552917517e62fd45ff836705ba08b459887570c4623cc9c8830d07862edc4f880ff157e232412a864b0cbe2c0a075c04b09622f8c0758bf517fe0af45cd8737083e2dec5818aaf0a4e18543298aa51f122fcc1b382dd045a2c142e1821322c90af6008841700460af2075c04b17c6004420b802301d62f3c5838b7b083e2e6c15ed3c70e824e9c28e822306f22b52075c04b181e07cc5f98be30832105c15e86670cca2a945bd841f17364f1c3a089f122ea075c0758b30857b012c60781f317e61d5c19d8b0506160d7c13c8b7b27922e6c158889d144e136428a852d0e222edc4f8931b01fe075c56b9189078a08c48df42b1960a2f8c0128011154a089c9c9427986762f8c01280110876107c5cd8741144e089c52141f38c9a25fa0bac665279103ae116875707860c349e389f106d2017404b8b051f12142c5db80ff237e4ee204bc61d045a15da029c74101d60cea025c4b10832105440d8053012e05d40258a1d14462fd48659313045e2f0c3888bbf144e2a441588367045a18743328b6718564f1c4ee805d0aee2bc4075c37901d62bfc8b6404b82ea014c04b827903e6012c58386b3059a23cc1f386b72626484c3fb87110f161e742b09391144e0af40e383c70bf62a245c789d517062c541b3822d01fe13ac17445fb883e2a545eb89e1174e2c841b3822d01fe1384174c427061a003a15eca8516be2dac4e88b6316222dbc1b3822d0e6603fc3ac8483061a0f0c5e6404b83e612c440c8419082a1a445c98bdb184a432c3998b7317d62abc29388ed0b862a747c48afd0426012c95841f3896220641f58419082e1054573873f07de4e44117869117262a744f48beb11e645d439983670eae08b45d78b29090603fc270830d07862afc19e88e712762b3425e8afd084e28ac19d417580a6025c258881902ea07cc13c82e9057a1a44583822f05990af6258881908d6118420a88f314ae484c21b87110f164e442fd82bd07de08bc36145fb88c22c0c583865312590af634e82bd16e62a145af8b6b16c62c44358873309060c341f9d25116dd0af661286b107e6107c5638a9517ae27845d38b2105ae1d5c31482bc87e72af45448b8f13aa22b45c18b1505ae1d5c15ec05d01fe0af2174cae7155e0b3421b8711144e246c6138b72859b2dfc5f3841f173d07ce258881b083210545118bf515864e0c1e28ba30eb207cc5738a770cce448c48d86df177e2bc43a08bc306160d7c5c38231083e2d9c29689dd01fe490a0f9c4b117ea288c54882b106ce08ac16b86150c9a19643328bc3177e2d9c6158427278e17ec4ee896311a226ea0bac053012e12c440d817514462fd45618a5903e62a4416682b1856208bc5df42cd85ae12c45fa8a230832105c30a864d0cca2f0c5b3875718564f1c3a089dd22ea03f402e8b1d057b0c3482942b18b9e2a440128011067625fc1138af127262f0a0f9c3c50962206c20c841515ce29dc333912312361b7c5df8af10e822f0c185835f170e1d5c118841f16ce14b415889dc82eb014c0ba81f2856346ac07e90e684f3105c3a0851d04462b8c25341f3812e12c440c8419082e28a43488acf14ca088c47983c517262ebc3ac810303e62f6c573873f153a4e448ba836704560b5c4f48b2903960c3410391a683e712c440c841f16e62abc2938a9d1f120d9c1158afd04264aba0bac053012e009400884170032008c583817515c62844117935b083e07cc50a4175803211840ba422f8d2a2db2111c4170aa207ce3a0851d094d078e563841f1579071e52e841f14a1039e20c841516de1b7c5424097896220541f5801908c228b42f4899f13b6025c0738b2d0f3a4c4c0bac09903ee0bfc11740e7812e12c41f580e7132612c40e3899f07d6276c2f48419082a05d486583e705d2078c14786f283c70ba40f982cd1f46021c00086f501721a5403a867282eb267c0f983eb0bd211840ba41c7933e07cc4ed83eb0bd2118435b817585fe021c03440e78f1e0c341f584b1102a267c4ed8175012e29a41e385e906d2072c07e80e71112071c35886b70e1208c412941c7845212c42f48419082a184c3848231045a094c38a83e7251e0bbc2b082d11f46022413c81a727d60e420bac4b10bd2106420a87570eb21c245d986b10c2615cc1a787f681cf12c440a809714d203f40e58369078e276c1f585e9116e240c487915d07e609e416a80e70d6e4a3c166856113d5039e4cf83eb003211841298099055a07dc7a540978962276c4cf83eb0bd2205420a83e903c6270c52b85792706466c34e86b7165a1fd45d9870917e2094c85f830d0f1e08c404b80e713da0da407f8abf067a228c473893b02ea4eec5cb417581fe205440c83eb0e66120c270870d235612f42e18b01084e2f7c51582252029039e25883eb0bd2267c4ed857907d2466c384823103d2041c0aa81bf13de0224482814911be1c5416b82bc812f08c41f485790962205452b8b2d061a270c35b90bf082a4e0c8cd8bf11766078c04b8223096220545cb8733019608c418689ed06d203fc2708861097248b204bc0cb01ca03ac4f68c09160203fc04b40538962206c40a83eb0022008c0b580e7019605d445885e9133e276c0e380ef13da03c45be836903a22cb418683c300a629a41f489c3227615e48cd86b717661c245f8825301fe1e04335823109b2) (ReplayFast.packedGroup 6 0x2c143978365082a2f8c15882130ce6116c02d91e50472234424a9238823320143ff8c0681db1f44258802500220ba412e8279057a04642e882fd160a1cec3358e2925ee18545f1841f01da2dea335c41509b21444293852b176e2dec4f8841f06c62f8c57383ef154a0c7c5f945d1861e1c3217ec4b10ffe097413c82bd0232105457e82fd09b21444293852b175e2dcc4f48c2506c62b9c1f78a9d17d60c7e02e84271da10bf6258825d04f20af408c87330ffe0ba401280111c524bdc30a8c2516e603b65578653044e03b208ccb9b0ffe2e4a076c7d108c211ac35f84b101da2f8c5ff8b05154a2fcc1b082130d3e163481c895d092a3a3c18f40ed8fa2118423586bf0eaa1ffc3c68afd17b62a745f5830b0426170c11680ed24ca2ebc241897b12aa1752076cafd06c20c2c24787550022008c07a89e901b21c4c0768f9d1f26239c3ea8119157d09e613c87ff10022f1a13ccbff10162f3a12ec2e90fa211a4008846100460bf412e8aab0f122c1c332817513e214545e7833b1736155c5db8585160a03d42b180d91f95097611782fd17c60ba41bf87d108d2004400c8461082a2dec20f8279173609743268667278e4f0c5e78bf3154a01ec3258bb70b0a158c2138eb885fb08bc9c782e906fe1f44258846b08c2105440082fd177e0af4583870d17162dac2e881ff0a5644d417992650c9a2b1c3648ba717ae1a9426e842720f917461178af5160e2dac15e8b8b00220064011841513c203d427b80d90ba219343338bd700f62a5402e8e9b1d3214442138ba68ba30af45c589e101b20d8c5b584f7082a38a42888ba70ba224042138ed1089a3eda2e8c01100321054122807b23850bf63c684b110020ba43aa84690022008c39882fd15561e24583866502ea277428a833b170e155c5d18af101ea120c06c85d11f990bf6258880105d20dfc3e8875508d2004400c8461082a19ac348825d170e4f1c3a093c313ba4f340ef8ba30b0a1934548807b01fe2f0c02e836d084e08b45a88e2d1d72258c3eb88a284bb4e3c174837f0fa200940088415057a1c34574825d03fe14ac89a82f322464994955864d24b22af45448b83171e1a9410984272051097615e8ae906fe1c54108821315120bf4333826f04e2080412e4715857a0dfc57487150a222e0c008802301ea08bc20c84150f022a2433386df171e186c2138fb70afa0ec450a478193aa2ba4012801100321054122805d044e01ec7549325084e19345c7471593aa00940088019082a448c9558a8900f6084c02e8eac8d232d9c15e8b5e8cd712c4400938f05d21f443aa8417082a107c5b3866b0c9a199c5b78a85045a1c34572830b06c2084c3488b630a222e74932826b01f62744526871307aa439a348c21306c2107c398878d09061a44437831a8e1b1d6c23584690e861c1e4f9839b0f3d1a462e187550e1a0c2c1868ae507362c42335c41f0e6238a489a833b09b214444e88ae516c603643358931245919ae43782ba8ba30c2c2e985d124021c4a174c7d1001e12c45ab8c170ffe0af45a78251967608bc5838b4701d7107c59b400f89620fac00787d11006305c4ed8691160e0af41178b7b00972e6c20f8be2801f0fac258804b181e03ac2f48c07001e2f8c12886150c3225fc38442518096303c25880eb133e0fac603836b001e2f8c33587030dfa2edc2f4872b082e105438386b705d2094c4b191d511a226143b684d909da137c22c89f1173619a44bb8715160a084c12847078096303c25880eb133e0fac603836b001e2f8c33587030dfa2edc2f4872b0ea6105c20a921321f629b459883c7061a040c17788a313221db426c84ed09be116c22c89f11736016c327866912ee1c2438a809716090bbe25885e908321054114820b0c261c54384866904621bd417782528dfb105c20a85730a1e133a335cc070962105c20a8631083e2e6c0848985132247548a482e9242629b487d8b310cd62edc2b98507099d19ae3a984e90206492c2fcc4b10832105411486130e1208c421382532252158494742e98bd21a7435b86b104a61c24118821e821318c43958415240a1db44f884e9174a2eda007c5f909620fac075804b181e17a42fd8709133e301c1b582e902121c54105870307ce1adc98987f724261e742b0857314da2cc45db83c7061a13a42138103001d17e625883eb01d6012c60785e90bf61c244cf8c0706d60ba4084871504161c0c31e825305ae1c1c12a85f90d3a19aa2fcc8d1132223248ea85f90bfa1bf421e876c8e0f105422082ff20a91bbe8ba8b308cd71a5417f86f28bf719144bf420b8bd208b411587090d66094a084c4b10bd2106420a865d0dbe1c24084823104a61adc17786950ddd042660384b10e0617a420c84150dbe1c2432e8109041617ec5cd420b8c4a1cb427a876d130a47548a4820b0a262edc21385fd11e21a74577420b882a499483d8427176d042660384b10e0617a420c84150dbe1c24312865d0ea627c428085fb1736082c4c8866b176e14d4084466b882a15cc9c1891514da369459845fb8cba106428ec69522610ba602580eb180e12c44cf83eb0bd2303c20a865b282a25fc22e84d90a52143c28d870900b627c45db8b9b01fe0ba4435871485d31cb41b58627045a082c7c6898f07e22eb2075c04b181e12c420c8417082a03ac573873f07de)) (q (ReplayFast.packedGroup 6 0xaf447992fb0a4e2cec59f89cd166e107c24180ff168e2b9c1f78a2f15022d2c25e836d045a24e44b091db0bfa1b3c4dd4053867608bc332805301d62d1a084c417083203b40078b5b0e8645d419d8041096211a40118a0d02ce06a45a18817169e19940848b36835311a40088023057a4bec078855d176a3bea084c43b001e28341bc804108d2004400c822f041a29dc5a389cd150201ec20f805d16764e9c5a1855b03a63a9a020c0ed001e12c423484150386042411c8b5b05d22d0c40b8b4f03e62d2c10689cd0636080c2ad938303522cfc19d8f8914ee19945098a81166e0174020431b801e08e408484b105d22d0c40b8b4f045e2d1c18d833b00a61994075c0eb16750c6e0078109047212c41748b43102e2d3c10681c3031206a2106c22f168e0e149e38b3b083e2cdc332852d151d06a657084b1102e2d3c1178b470022008c4e6820d167603d420f84f301b22cdc7e286650a2a3f3459f85d3035108361178b47082e1d040ba84af144e2cdc0658a8100ba0832174c1f70472003c08482bd16761ccc0768b5b11e62cfc0e184690aba07f45068b3b090600440118415139a03c406a84e11f6a12647e289310a4e227c59b8441024908e610081090022008c11c83b10756304c1d88109045e0bec0768a8705d20a8c00e86f70cca0b32174c3b102122a1c011839d045e0ba407680250022006418d8a0526b6282450a87350f1e107c3d58a0f133a2aac2f782bb13690c6e18d801d05990c6e555857d1dc50ba623490c284f3105c3a084ae847304242588469073a0ec41d5855b15062a1c0f58239004611a40b38afd165228a45c991c514c908e640b8a1d15f63ef20f8cc03102e2f4a084c4b10212204c0e180ed001e07c42f48b5b168608e43ce891521f6295c98985610ae616b43588a4904a62cfc38483d1020608c413c82e903fa2732174c75306e213b4095889522921c2c55f4279882a016c769845b0e0508e625881091026003c0f88b4303da003c0f884b10212204c5a181c303ee05ce0078a49161a1e3c0b98a0c83e312c41008a37003a1aba0f3c20103ea287208cc65d0d2a08840a94109801e2d4c1d5800f16a62c04084811913da019c06981f51459046600781fb16a504260078b5311ce17dc08489ed03ce07c45348a2d27c60e74596410981da302c20a810901fa03fc53493831765042608a88ef2302003c5a98b0104022f2c0e184690022008c0f581f514d228b42ad80ef274a05945cb84d9095103b600784b10fa203b451b8119158204243fe8b53047208041ce84b10ffa2c043c6875508d611a420c8025003211840118415165a0f3c18383b1145a059c13c8aa106f61b7c45782f308262fbc569828707b61a94534809902ae3f9c7f782ad1e8d09e61c58735061610541b082e915a608ac13c841307b629a41c9815712063f6c2f78889038a500408189ed172e2e945d9427986160d041be89ed01a64ab4473938104f22afa174c36106160f6435982f317de0df411689ed01a64ab447385f7157e0e4c13cc0ff14d22ecc2ba81ba847303b400784b102121ff41d58b5282e70e4c0ab81728213003c5ab83ab021107fe235846906a60f5c9be41f9882e2f12084c0ed180e003c5ab84b10fa204645608a370832105458283650e5e08e45cd81ff06f60c0c36f8bf304f2185432e866917c6218c0848985130e475474793ef15ae0f640a8935f03f227c444d80d3146109e625880ed0fa2105411c8b9b146e0ac4431906d01da301c25887d102322b0420c841503fe1b7c5f98a3704722e6c15888630c4a003c5ab837b160a1cbc1b2830b04f208c44468ad683ff08e45cd80ed09621f4451b8011003210540ff82b110c60ba428f807b23490ba620a906c856310548f641ff954a08e45cd80ed180e2c14397836509621f4408c8ac1146e105430a81ff17c6084c158864f0a362fcc22d85c300b6250c8f242b1954a2f8c1098c070e5e0d944318109130e3a3c18d41ff8c2a08e45cd80ed180e2c1439783650616003c5ab84b10fa204645608a3708d6004420b846100461054322865b0e962fcc431822d04f212b4253855101de0df40ff8ba505e62edc56b86c909d2109c352907c84f31d5426c851f0a0e1db44f88bb7130a03fc21391d5157e1f542fe423981da2c1425887d102322b0451b8239069e09e41588aa50cd6196c174466b954a301c1b2872f09b218543b689871d1e2f8c33982130a521c4c4f842b1896203b43e88119158219743348be3083e218a13cc00f16ae12c407687d102322b0451b827905fa19aa13cc34f17e608e426c80ed180e12c43e8811915822a94158862704f208440b84279960a0d94397876d130e3a3c13c8c008cd7003c5ab84b101da1f4408c8ac106f60c0c74f826e869f03b4603800f16ae12c43e88119158228dc20c84150cd6191430782fd869e0d0c1838952847303b460384b10fa204645608415047219aca0a864505f919ae20c84150dbe2a94582802500222f8c113841f0c66084c5bd864f206108e625880ed0fa204645608415047219ac5f1841f16f619a422c466b81da12c43e8811915821054a0a865d05fb41b44314239960a12c407687d102322b0420a8aa504725054174c86301da301c3979375130e3a3c1b2889b04f3003c5ab80db04bb0ec4518423997e62a941168c070c4e) (q (ReplayFast.packedGroup 6 0x7a41be8b0f06de1d4c20b83db07ae07fc538858316661d2c3638b9f17764dd4081924b132107a6554822b002200644fa807b23ba0b5405c8695269105ce1d58052829f4e3c0358053008203b425880eb18160b345f3886315521ca40a782f315b208ac0b98b090e9e07e40ff89f508260b548ee41738c621054109817313ea2e945dd84e9066505ce31889e700ba4d420a7cbe7181618c4554802500220df41b993f713ea2c244f3805d264a084c4c6867323b61acc9a78ad881d70074029406b80a60104076837f01d60af4035822f160e05ca035c0eb00a60dfc02080ed08d611840358b03155e149c329865f1f121e143938711029e0f749f293790d85053e6018aa917ee2f9c58483610426053a035c0eb057a014c076841503d2174403582cd173e2c2497b8ae707de1364288852b15522fdc5dd89f506c20c7a0f4c04100a605d61bf82fb26d903ae02980eb02ea0ec4543417580a603ac9e383ab0022008c74540eb896203ac0ba86ad0082014c1bf80ed03e24db414c81e905262baa0f4c4b1184a205c0efcc29170d05d6020805306fe12c407680eb03e24db416a939f07ba1d6c2358469082e118420a81750a5a38a491187850ca61c449b787f30b0e1b0c08382be82eb014c1bf81a9096203ac0ba83ab15e2205c57e41a98a424bb20bac3170082014c1bf84b101da03ac0f8936d053211a400880230aae03d40ba8b8713ba03647e74175862e004401180f50e6a205c5c989e90576036427988ef1f8a24bc28a922d175d03ae029804101da12c4234801108c2008c07581a9062e077c5e9806b15561e240ba89f50a2a155c5cf80f501b216147c385971f95077e1bf93768353014c1bf81a901da2c240ef8665067503ae029837f008210ec075937703bf08bc9c7875b00a603b42358469059a2c243a087068353014c020937681d710ec029837f008208bc07680eb278e05ca075c05306fe010407681a901d64ddc4fa41a9887608bc1bf874102e74ddc16640eb80a60dfc02082f3045e03b49e681df0c2a19340b980eb26ee2f9a0b9d377155103ae1b1805d0aee038e115822d1595014e076800f09622d6c0298ae101c603ac5a18817169e08bc0f9820d168e2d2c4e6836302e6107c30d8b3b0e82289c540822d0a8505ce00780e3096203ac5a18817169e08344e6805315c211a40088023166e05d459d855701ea03647de40eb81c6003c0298ae10e6a12c40758b4f02e62cdc5818aaf0cbe18543298a81168e2d2c1b08213045a170c8b286cf1e9d05ce00780eb01da2d6c4798b3f057a2cec20f84dd168e2b9c39f8a2f15024e441b089cd00ba3b42075c2bd04a1038e007805315c21cd418580ed16b612c420b84150bd22d4c4098365168605cc0718b3f2706133c26b86c71492141c1a889cd16761fdc8cd8acd0d6e1c2447386bd04a5038e258800f008203b45ad805315c21cd42f48b5306ca204c5a18173122a2c340d487030f1e13a410580e3136e07a435b86b102aa094c38483cb0c4a2a4c4f740e38416003c5a984b1008203b45ad805315c21cd42f4836510262d0c0b98915161a06a438184e9149203ac2408b3b083e2d1c2fd8709084e189447880e30ed9082e258800f008203b45ad805315c21cd42f48b5306ca204c5a18173122a06a4381820b167608cc2dd4239833e3f6a119c551077d082e4e68b5309d212cc57080110046105424780d9083e03d429a8fb3168e109c2fd8b4a83531bf42de8b3f09b214a428d89cd167603647e98acc82e7003c2588b5310262d0c0298ae106ca1cd418580ed16b601042b085730af22cfc524810303522c343c780eb02e62734276820b0e0608cc8c98b3b0aa208e2119c4b10bd2003c5a983650ea603b45ad875d08d2105c00f8935127a24ec747924b131e37dc56682ef17b2174c59d8233168d082e0078b5309da0c2c1b281a9161a040c3a984b105d224f449d924b131e082c5ec86150c4a25aa174c00f16a613b40818753096217a40768b5b2252109c21f8b4b260a1ac42fc42398a3616fa0d4c103001e2d4c3a984b10bd203b45ad8419082e1e748ba90fb26261a7435882530e120f4411888f5067a258449d91cb23262d1c3a58b3a82e7003c0768b5b09622d4c4098b430ae62cfc2bc8a49020615840298ae106ca1d4c2f4830b01d6120459d9193028a24d449e861512ae492c4bf85f30e1103ae1c483bf00a703b40078b5b0eba12c420c8417061e014c5a9881316860edc50680eb13e645d43c58b0d03522cfc11c85610af229240b983930206071448189cd126e07e48c98b3a8473003c20b841901da2d6c0759175161a0c34020805316a61ca4258881316860edc3ae830f13e61e2c5bc87530bd208e452489b707d207a435b86b103762734129870901f60dc41e5823111460c8211cc417083203b40078b5b01d645d4020805316a612c44098b43076e2834234819302e607144e681f90aba16ea0d4c417083203b40078b5b01d645d40298b530962204c5a183b7141a10542b993830d8e29240b981c51399042620a8f1505460a744d540eb801e01040298b530e5212c44098b43076e28340768b5b08d21c443a7874d086e2cec2ae8b471492107c38186fd0b7616fc59f856109b214a408190b301aa2732029c0ed001e2d6c258841506763e2430a84d90212014c5a788171686) (ReplayFast.packedGroup 6 0x158c5ad486190c22aa2464c417140522de20c84171c6a38cc3dc48b18022105c01184af15ee129a405c8b1101620145e548b1956e2f1a456c73d11d1155607287470aa9228e3a388e8913b11047604555882e1554257489995f62872446c805103a2f4a352c419082a205430545898d4a162460146a58d461a945f543db87b6041c0b0486190c2159c51c488997be189c5eb486395222efc578822d0c3a084c98748618ac2158c3858a8c90bf15842b3856314da1c2c5db458da3aa1a7c2c64819882e1d3c25347f7844a1fda096c12d00111c36397870c902f432c14343fd87fa27f22bfc57f15322fac31c8bee83ff07fc2bf8a98902b11ac008801f0032118401184152826172c35f47f788324dc23f6c419082e0c3c96e47d9878647e2389c9cd15c22d4c59f871316751f5e2bc93fa8fab1d6c3ae884e8f572fec5d789e915fa1c4c5c946198f5618645fd47af97be27842768ba68c331eac5f5861917b51eae3ec86170c3e2f7a304c6610c111e267f590651eaa417c0cf86ff14791e069c28e5e8dff1bfc15a82af1ea51bfe37f8f548af7106420a857a8dff0ae481f46578476195c30744bb81fe225444f9149132212ec37f8708869f0e641a784f909e62f2a1a7c4d913ba0d3c4f646d78f02276436b89d48f031e0436b84e7170d1e065d184f317051be626c8847106e1c54272c4e50df22e8c27f8bb289cb27744f684e513b11c56234841708c210542678b9d021e162a389c0d907191c361b2922125291c2e20b8415021e135a384c3710ed51c1e1b8836916a51c0e39a872916011be627684e717951b5e27084db13b91b1e00487fb16862cec189894b0b3d19ae00487fb172e27541b5866a8d7b21744808b6f0c622fba35bc6a523991ab611b8b688cd71ca407f91a28be7008c2348167004a004400c85f3141e032c77d463b86d60fec48791ad0ed21ca43958be28c37003c20b8415021e2e7426b85ab241d003e007800916ad03b600480ed181d182611084048c0f1a8485d45fd80b63e322fcc4190e4e1cc439485ed17bd17ce00487fb16ee4fd457245e3820e4fa22ddc5651775150e1b785428b131a845fb45758e5202fc3c683d50ad24a8c4c2452b9322091c23244bd86ce12f448784650a562cb42a1c2551e063bfa232c36708c914ae1b38335022d12f68d688cd1dfe09541168bee88cb0f0c08b44438c2a00243fd8419082a301434e86d6886f0f0c1fa442997b6188c5eb44058832217a0ffc1ff0afe18e45f543fd945a18e451441518a7a05421f7c46d22e10f962c88c1487a31364214439989b210121a7c4f107f90cf601692308627200418943218cfa1eba18dc38127f90c0e0c4927285fb1ceca0042f383c24eba177c63908850ba617a903a857f0d8c56642bb86e21be2042c11d01090ade42582fc84a720049ae425188ee181a119c3df0731086e1bf936c83f3169494141f185da0f920f4c4770c1100263d08008819f231406741738b6249fa0a8c71f08c9053e2d38898810b00c44e5406b8012003c17d8b5680a7106420a93288013014c258806b001228dc04286ae81d7059c77d40098012053c020c4150a5201d422d400980a60104076800901d627d40c983b1073a0cdc51a8a67166503ae0758150810b0104042400980a600240b983b116f105ce004814f02a201ac029804101da302c4fa8a71060e0f6c209837b06e62aa45848173280615d45dd84ed03d24da430a865b0666084c5f341e9808228ea0b9c001036216f496985ba801305440358053008203b400880230012302c4fa8a7107b60c1c1c58413036e06ec0008575177613b40b98373054628d458480ef1df6034c2d28ee082e70ec4029400980a60ec4029815100820044011830714160dcc077800882a3053c035805301da12c40a886fd02e620445d782fb0962204402980ed00d605441ee804108260d741be837313d22bf427681e917b2261c1d88e8f04361ad20f4c6150fd905ce02984b101da01ac0a883dd008207a43be81f108260d0c1bd81ff02e6016c0fc820b854602e20ffc419082a18542bf860f17dd07e6020805b269507a602982f103d107ce05c8589016d07a60358053096203b40a883dd0082104c1b98b0106fa27b41c5802307620e745168b2d01a61e3c03388e70bee0e4c53480952679053e0358053008203b400784b10832004400c8415029e05441ee81e916ee2fec0f8841306f60df44c189ed00f618ec02e817315a6432c33a91a482e701ac02984b101da05441ee804108260dcc580837d13da003c1bd898306ba2fec16c822b04aa232c1d88e8f02e628b20f8c2fb00a507a602984b1029e20445b982fb0962204402980ed00d605441ee8041001e104c1be8373134627a457e863d0a022f644c383b11d1e1ad40b9c0d300cd054660588111805053e0358053008203b425884690832105c00c8461004610549c7814f06f60c0c15b86df02a20e2c2098c0b10c62fdc56c83db07ae07fc3a987290c4a08c4538809902d22ccc0b982cd0e9e0d6c58484d706ca2eec98284e913ea147c7a1417386060dec9bd865d0bc61bda0a7c053008202140358053008203b42588c0b10c62aa4394836f0c7a05cc584814f15b20bcc1be89f50a021db44c38e8f0762019c0698a34829f03b40a784b100d6218c5548c0b0e524e3c02980410456)))) (q (q (ReplayFast.packedGroup 6 0xdac4158b7b0e521fec20c84170c2a1da44c8824706460f042ef85dd04da45d411b8b1115720b6c21b43c181162dcc08b819b16ee0c2c4158b7b10722cdc394836b0ff618543b489871d1e0c8c11087f71d2e2b94065889a86472ddc394836b0c2a1da44c68975078102ee0cd8b7701162dcc08b830b10722cdc1b5882b16f61ca43fd832316be02ec30a8769131a25d41e0819b16ee022c5b98117061620ac5bd872910722cdc1b587fb0c2a1da44c389490832105c3a5917525322c4205dcb7b0e522dcc20c84150b822dbc30f8769130a26348ea895901762dac3a582210bd502ee20a84190b822dbc16990c11572084405d432393a22cdc5bd87fb16ee2dcc235848f015e13e44c6898712ea3a3c8d58ae506462dac34d83c10c56409485681cb0a6a186c52643c196e6106420a86150cda432c2bd8ab90d3a0b6c36a43238022008c95f926c861712c440f8b37060208041bd8f98833716440cd8b7f1062002415e869116f62f541f9419b822e014c5b787570706022c5b9819b16f62f5441e8a73151627442588ae70a2218544068b6b16c62cdc07f8301040217341d7841315722b941e0823127de0c2c778419b8116045c0298b7316de1a7c00487ff0f1a18244248b6b166e1cc41e48c80822f022c5b98a8503362ddc2898b7b00121fec4248831166e2dfc16e878d0792045c3528b6f0c464c9a08bc19b16ee144c5bd800910922cdc4188b7f07921e34542808b16e60b741b387fb022e242c49983230fb62ae434f844316dd144e0cd8b77150a022c5b9859108d60044230802317aa20f44e884b1057a1a441f98b7f101a2cdc100837f075e4de457280f50d8a2ae406c86a305b20bec7d643f393a21cf400888e9061e38f457281a381b239120cdca8501162dcc01280110ec618e40d1867716d60fcc5bd819b0962207c59b83af096f2b94113932283372dcc3fd882b03362dfc35289850b1a2dba1f9cb6b01162dcc31c846b0f42002477f869b1322091c1f98839166e4c7c2328ae507422c421f9cb7316fe1a9440a8b6f0d3e42ea0d1c1a301162dcc2588009103e20145bd8b3716fe1d1410083dd11d20cfc9cf82d50825068e0458b73150a1fec0d18b37108620e45bd8b7f0e523bfc3c6898712920fca204c3d50ad24a2a1f9c7a516f5068e3fd8a8506de022c5b9863905ba068c5bd882b16fe0f248aa821f8ed21dbc39684d9125a2d7a0d1c3eb06de1d8c5b98419004a004420b801900461e8477f87d5109e261c4c88e8f048e1194588879d22ea1fb43a58ae516be0bf41d28a0e8117068c26c808b150a087c5bb836f07e61fec420883516f62dfc394876b130e25243c68b770e52095a1f9c08b0346087c5bb84b100122dec4ae82ff0d2e3b6c37986730d622dfc404896a843f2a142c88845045e14443488b6b16c61cdc24182ff00122dec34b800916f61d6c9c78419082e1cf4392879716220c343c5822f16d61bcc37b869d0c9a0fca045c08b16ee211453f800916f5022e12280e70832105436f8305034613649c78763081200245bd895d16d621740458b3704020dec45784130de60d4c3e4408b8e5600245bd84b1048a039c182836b10121db45bf89852352475455c8231043e1a740454409848a039c26c87fb1096210441a8b3716f62dfc1b587290f1a0f243b58985132224cc1238c770fb61adc34e8ab903e229342b48b630a264bcc4e841a383462a14073896116ee10243fd884b108220d459b8b7b16fe1e344aa86b70ea62ae2204c1a3150a25845bb80e70eae4e3c258800916f6257425b8b6b10ba2cdc395836b10122dfc86a91a911d2293455c87470e9246741e3823116be2b945b184090616040c8f34961908a448a4aac0090ff61ca4638475387921e3400487fb082e105463b87db0ac21a7426781f116c615a452644b79082106420a86df060a08042df88af0f9a1bca0d1c95516ee068c4b084b716f62104258875312d70ecc59b475390120b5c5bf91a9157112de4aa8b7716d618cc3958753048a105c20a80090ff6212c41a819b166e2dfc4c282d70f1a47544998ab918ee1acc2b0867316de133c2e18b5116c612dc25a8e7912f525864ae8b7b00121fec4258835166e2dfc16b878d15721acc34a8b6f0fee189c9978ae4834725545bb836f034625745bd8009109620d459b896116fd258e20b874b274125861e4878d00121fec4e9495da71e21043a2869311e212c44748b7f10122cdc183820112af0a749b241a392aa2ddc5b58957034624b45bd41a386de00243fd884b106a066c59b8b7f13220f240d1495792aa2ddc5af840905fe416a204c4df09f210224aac2450b22009400884170046105442282bd045e3e24348800916d62b941138b7b04262f5453980f513a20d1406c8b9d1f2613845b14943972e24f65bb841f17bd24ee4e8841f13c124e63a2874915e922d630a8b53116a2d1c319896a8caf106420a8656926b0ef45254931884e3ad2497c30f0e921c92496c54f119100163b080049237136438a88c90dad244e5a98b4715c2237c9654905883210549ab87db155a1a7434f8c0515f1240e20a853111eb1de422e48d18aaa234494a876b0e5a2ba2479c36b268123c620c86930bd9179e2f38b4316a620745a743e587ca2ce45a148d189b2234246fc4d9069e23461cc926509e313c44ff48cb967e) (q (ReplayFast.packedGroup 6 0x91c0eb836b1e6a4f9c1fb8a4d15720f0c1748285162100e69c78b3716ce10645bf880f079212c40cd8b7710a20dac01c89d10b9207cc0eb874707ee049c4878065235a1eec3b787090c2a1cac2f28b6a80732d9c5bf880f096211a420c80250022105c00c8461004610541158b5f0aaa2e94507858516c607542b18039149a1ecc0f28e5484570dac1e4880f004a004400c80231c8645f44c28991141e24cc123919f039e29341d48b1121d231bc55c85611bf5049e5bf8b67082e1c542568b630196158c07f84bb024d07ce4e88b7716fe2d9c5af8539015e1c544c28b632292158c07f91928337203c258883b16f6066c4d78247134e25243c680250022006401190d916be07cc8d081c303aa073c0eb8a0f149a27442928385020e27ea0f9c36706d22a144e8866724cd066e63b82530ac2158c526870b16c5045e05d8b3701162d9c235846116e6208c258819b10a62dfc42a83c903e60b7416d8a851572014c08b83a707721afc5888ae503e21e441af8a4d0fb6073c93e41f381162d9c05d8b3716e6208c258819b10a649c420c8417273e1eca0cdc0bb01162d9c59b8b73104612c42358419082e066c5bd885703e608ac34d86090e7e2a148ba8367162210dc165c90d04af25243d4422b83e602ec0458b67166e2dcc41184b10336215c20c84170456182439f85e515d62a148ba86150c8e08441b38b1116de10dc1168f69121d08ae0f9819b0176022c5b38b3716e6208c258885716f610640128011082e10545b5822b150a0d9c317906304ae2dbc8658ab9078a1fbc58891750e861dc425b425796d62dcc542862f08d611842f8867105ce2ae436186068457066c5b981f30176022c5b38b37104612c442b805316de185c83182ed15720b4c35091d512e21b520f9c19b03e602ec0458b67166e2dcc41184b110ae49c42358419082e0b5416e82db150a2ae4029860907ce2dbc5b5869b0c2e00047fe87e10e4a1dcc3a0877116be0f4485641f38176022c5b38b3716e6208c258885708d64e7c16e8a850c121a6c737419b83e64e7c16a819a83e702ec59b808b16ce2dcc41184b124e206f620c84170f65066e0458b6701762cdc5b988230962209c5bb8419082a0c3c19f834b0e2e4e7c57282dd05b62a1455c8323219606f4108826f25d219b205dc3b30175045e20c84150d3a1a7c6028b6e81770bec08b8b7b001202ec4198b7708c2022c3fd8b670832105c00c841503e62ae4865822b0fce2ff40cd422b96f6002404580bb106e045c0f98ab9081a20cc5bb8b73082a10648658b6f0c3e0f743ae846b082e08ac1aa834b046e135c33a87e3213e1c9434d82a30e9a0ec43de839d0be508ae5b482cb051e000210fc7e70c2507ce5bd8009017620cc5bb808b0ff62d9c0f9819b833627420f9c11716f6002405d883716e6022c2348415174a05cc2ab8a8505b2417208bcb7b001202ec4198b77106e2dcc0458419082a045c5b790cb1572087c0fd8173150a1c8416c822b0a86016c17d81f2843f27445bd800910662ddc5b38b7b00121fec0cdc0250022006401183ab07622b9413d8a0e82e70c0403981fb03e5045e5bd8009017620cc0458b6709c62dec00480bb10662ddc39487fb106e2dcc30f8767130e252408b878f043d045e5bd8009017620cc5bb872904ae002205dcb7b00121fec0458b6708d211845bf80bb150a045c2c28b630ac605cc5b7819b16ee22ac27187290ece26144998c6f043f0e74588419b96de2dfc5b3856308d611844238b730d7e1a7c84d417396fe2d9c08b8b630ac611a4230858516f600242358173108e1a94323869b213105ce5bf8b6716c6158c5bd878d00121fec5bb884d09c60dbc35980df157226141e992a2822f2dec5bf878d00121fec5b3871509b2045c5b7817316ee21341b786b301be2ae44c283d312661f7412985610e1629320b9c8470ef21a9208bc71516fe2dec004846b08d211842f88117108e1de45b981730d7e188c34f90b6822f1c5426c8b7b16fe00243fd8b771156039e3948767130e252417540bb96f62dfc3c680090ff6022c5b3824506f602ec5b9938f108e039c5bb81170e2a13640cd898512661adc1298ab90f5a29320cdd2950615045e5bb872900121fec2718b630ac6045c4d491ad126e037c3b392950e120cbc42e8ae513a23a1c93680e916bd045e3c680090ff61adc204923f1572293434e81f081772dfc5bd8009011611ac23086cb109a014c3048b6f0d7e1a6c34f90a08117022c08b819b16ee02ec10f836b06ca2cdc185c3ab15c9087e5bb8b7316fe20142588323043e2cdc4218b7b0e521e34a17421f96ee2dcc5bf880509620c8c1f5884f043e26144c389910bee24cc7478247079220148cf83f507720e9c5728b110e5e37dc44d879118de0e444f787db24c223f44e740bb81162dcc08b819b16ee0c8c01280110032008c18587fb105620e45bd8b370e520dac3b48985130e26442fb8e8f048e0bdc1e080bb068a0d041ba838115ca274403392f301a6293450785790fae06ec58881550f1e0f0c4f743c1804a004400c802303ee07b450793d514990c8e20c84150c2a187c2e08b6e8177022c5b9811703362ddc1858839166e11ac20c8461082a02ec03983230b8244b45b782370c3e1b0c55c82db0d4241aa191c117017601cc0cd8b7701162dcc1858839166e) (ReplayFast.packedGroup 6 0x1c1c1fb42d388d200e49c781f3033612c4414855b0212095c3ae836b0e5202ec3b48987131e26444a4894f048e0c14175874f05a60a12175d38f0eba106420b91750e4a1e2c17542d38072004401188df0a7203c41698fc513ba03545c343058e520dac234855b0072106420b837705da0a149ea81c7020e079430d87a70a5e1e2c5a0814c85a713ec0ea85a2850b285420f8a208213095c01c938f03e6066c25888290eba11a420b801908c217ec3f6878b0fc61e741db855b05a60dac39482eb17fa0a1408442ed81d23082084cbc302122e8a175c2eb163a277450e83c30a024f42175c72906d60a12169cbcb145a2cb40ea83c305a627b438382cb07ed0b4e5f78417003211845fe8bb30213109c0844285a4f2022a12bc039271e07cc0cd84b11052045c6038bcf06d6022c4c389911d1e091c12b85fb17e618941428b3107860fdc0e181d514620b5434a82ce850b0dac258882905aa1d7420c84170f3a45d43f687270e962c145cd93f505fa0afc0658a3113e207bc13a8aa505ae052456b425780724e3c0cd84b11052301c5e7836b0116264412389871d1e26142fb875d0832105c05d8be3083e2e6c12b8b050e9e45d43928b310f161f8c3f283c313de0fdc0aa81c3039e075c53692c913e1095e1b584b110520b546fb93f50426032c552825707ee0f141e18ad702922cc212bc1c303ae09d44f841f3a71e00e40f98b57114608ac25541f3968600e45a984fb102607cc5a380bb23c2261c4a488130f5107ce5a188130e5213ec2fd8b4b0c4a086208bd38f0072045c5a18b5309f607cc2fd8b4b0c4a08ac0078b5704ab1fec394821982961d9a0f9c11700722d4c5a380bb168613ec9c7841f1676228c00787fb23c2261c4a4938f1146003c3fd87a916ad05263ce828504660ba419b4117a71e00e420c8417022e070c0cd84b1105205245e58bcf06d61ca40f982ed01762efc3b4841f13222e1c1238437163a45d43a78af1263e02f45488ac3060a08dc88c41f3979612c44148bcf0e520dac9c7875d0bf62f0c31281f30ed22e1c4c389911d1e091c21b8b1d0f3a0f8c3f68af1255a46ac1fa80bd113227741e38ac3043229620a4c039271e066c2588829022e1d7420a81cf03ae095453489ed07d2186c5d981490bf62fbc21382570dd6415212bcbef007210548d2832300e618a4550414984aa00e49c7819b096220a408b81cf14d2186c27181d713da041c1f481d5145a070c3ae825717be03940a48aa10c6a0cb437586e7059f021c9b24255822e075c0e781d500724e3c0cd84b11052070c3ae8419082e0dac27d808b131a26448ed8247059e0b4c17583e906161f8c392874b01760cbc37586e700024d9405b905b00b614dc09a80730452095404389fc865f1d74196c97f06474e3c01c80250022006420a9061234a41b418282f500f6090c09a430b87d200e420c841506160c6489886e920c210fc82a43198022006437586e70cba000405b81bf020e01ea185c3e9007211a420b82ed1e1a1fe438880bb06161bac373800126ca06fc0dc8179020e14dc256430b85fe418205dc6150c7a02ea176c6e10dca1ac4830863d0d790bae1b584b108d2106420b84610b0e10dc52291751e1a1d2c37086e514ba18c483042d3882a186c5d289b8859f00e49c7819b06d6022c4c7894f09f612c44148469082e10542ab82cf0a5e26042b0859a859f0b3c375905a859f105483f425788d200e49c7819b096220a42ab8117039e071c30d852f2109066e4cf88e911461d1458d841f170e20845cb4117a71e00e408b8bcb06d6066c2fd8bc30c4a07cc5c388df0e5a1db44c8824707f2267c115c74511d107ce5e5836b0832105c451874b133e2f3c8ba8729163a1da48d7843683372f2c1b5938f177e107c3958631170e228c4cf863b0ed20cd41e383c5130a296456191d50c361acc5d182cf1785045e9c78117133e208447487470e8a250a08bc4b11052045c1b3836b0e0e0d7c5508c0713da2c040af8b2d0f1e0fe4486894921b22e5c10e8bbc82bf1d7420c84170f3a45d43f6874f1285045e08b83f8824f15842d041178072243c8d6808b0e02136427e84e324ca27b205dc97f0d79022e258882909f63b5c06f876f17c618942fd8bf28073022c5b380bb166e045c01c815f16ee20841b584b10336049c4148b7b03e60fe448791ad01be136493284e283e72dec59b8b7706d6208401280110032008c0ea81cf141e293430d84e301be26441238437074a2c420cdcb3716ce057c5bb882109620dac01280110032008c428819b03aa075c50789d107760ea457288d1162246bc48b419b96fe0f245b38b77104212c41b5938f0832105c1fd819b0ec21eca0cdc90b1266243c8d68b7716c6138c2b1832d0ed5057e59b810b03362dfa085d38f02bd00e608b938f0176022c01c810b02bf20bc456800e8217022c5b380bb166e045c01c8b77104212c44148b7b024e042c1b58415174a138c06f814b84ae261a085cb7716f61ca459b836b16ce20842348025002200640118b5f0aae237c7218985130e263c8a484b91292253c0f981c303aa073c5078a4d21b24a641f4861b020e4ef4588852f0196057c085814a83e72ddc46f8b5f16ce105c20a859f0ac226045b1852f063240740f28a4c824f2d9c2e48b77166e2084258882916f61ca44e887091322))) (q (ReplayFast.packedGroup 6 0x1b4a05dc717003a00e425883b303e60d243c984170ff6179c3fa90d50ae615845248b3f09d2040c3b68145130a263c59d91492302153c75d9129095e147c22080cb02522732045c08b04561a64737408b803a11a420c841701160c5c0cd81c9001e17a405d81d917f62d4c6038b9706be1d2c8ba8b2d077e0f0c04381f70902258c2a889ed0b564b8c25792f3017a486453493ad15a5076605d801d0072022c0cd81c90bd2003c20b81f327ea07640658b9b0e9644fc25741f38832105430a863d0c4a18dc0f98a9c83b30074045819b039217a40a5c14b111502ee00e80390116066c0e485e90e76089405d8b53169e13d431b929527ea261c06d8949253228341d28b0c817700e400e808b03360724112873b0bd20d7c05d8bfb09ea4a544c38e8f12920bf45149299074a2ca205dc08b06be00e400e819b0392089424785e90b220c5c118823709ea18dc98680bb252a0ccc9fa83c70786264406c80db048e4a1c0ec88bd22023a4c13a846904ae0e942ae8a0126220b9c82042579562095c522423786be1cec11b89ed0556243c48685ef12920bf45169299074a2cb2155c0bd07ea2b4c1e38a6904af15e46fd423786be13dc06c93a2846300e400e808b0336072411285e90832105416a82db05ba08c45698aa1219608dc1108bef055627b412b8e9523550aae039925684af123c0088023082a4afc4f684f701b24bcc534861b176614d42138fb284631cec27a8637252a4fd44c380cb01b2036c4a492990462095c13ac9b5074a272212bc1fd04e908c64fe83a514f908962f48bff180e2d5c31b84f5080e4fd44c880cb01b2036c12389f1146207f411282d505ba09d4552422596ae245c1d28b30817b0b6c05e41f38b822faa0e4c839001208041ee82fb07620e74597838b14622de459889f114ce4cac536419b8116007401c846900461abc258885703e62ffc60386370e5e0d9444589871d1e103444d80cb07620e74518855b0336059c0e4871d07b507ce00e86af0962215c045803903e62f2c5e386371116261c74783650e6a0c5c44d83b10196057c44c41f381161cd400e86af0962215c18b803903e62fec1b284fb01be261c747889b01960ec4514815f183507ce00e803903e61abc258885708d2008c20a840d07620e742ad8167145a41bc8098ff5087a11040e9816d210a3afc4f6813f1f7907ce00e86af0962215c1ce808b0e6a007435780390c6e222c4c38e8f06ca226c06589490962215c1d8815f03e64a6c58a41f386ca0bf49ff8a088337032c18b815f0afa285415f89b482bf11a416541098a724212045c01d0072022c00487fb021220e40af8afd0e062bc458084fb0c6e1d9c4c3894900121fec1ce929915b9057e1d58109803a022c01c81090e062b8458080090ff62bf431b836b0ed204b64c389490259042600487fb003a1d7401c84190fda1d343c5879d0fca1f8408483b70fee08941518299051e17ac30a86751f46057c55a814915a5057e00487fb02be2d4c5a78b0d1696283439483cb0f4a47e44ce815712be2924310861b167d057e00487fb02922fec5f782db0d423c3a0a4c72906d650ba084c0090eba1fb43f087fb08321054865860b0af618540848b4f17f62b3c54e82d701750426004875d0fda1f842bd84150832432c3ce8109156a2b4c5588a750a563bfa084c0090eba1fb43f0857b02120b6c16c8a808213105420c80090eba1fb43f0860b0c2a15ec3ce87fb02922d4c5408eff021226320a4c0090ff602ec5968aa108ca2444084c9750db102ee394836b05561da2045c01d0eba00e420c841517fe301c58286370fda0eac00785e916ae1f8c3f287e106d6022c865900d0af62b5c5db8aa505b602f427491af00f1022e603836b0e9a2ffc20c8bf30fee089414c828f0bd619d47d18ad705b61a8405e89790da9007600e938f007210540458835001e46a447488a304561c9c4a180bb09560dac0848b8b157a0bfc34b86f30d3a1ac45c78231239647544c2876d022f10f483a410980720dac393841f09ea24e43b689871d1e0bf41de82848117095c01c938f03e6066c25888290212045c0a4808b143a057c57842cb8e964dfa0afc36b05964f5452c861b174613a40a59294811700e49c781f30336095c084811702920dac0a5808a82934e3c0cd84b110522f2c5168b0103aa0d7c16593d507ee29a41e28ad326220ba208bc25702121c0c01c938f03e6066c08b82d50eba106420b82d305da2f2c5808305165a45d43a58bdf02920c2c0af87a8829307cc1e2814915a50c161e1878f060a2f7c18587a502bf0d7c4ce89a10bde091c95883f702be084410981c313da3a5c550430b86be032c072832713da3a3c486815e860b12c49c78419082e1d2c39282eb04224ac443789a125310bb612b81090e0600e49c781f303360dac18282ed0ed611244454305930e07cc12b803912924e3c0cd87a885db2bc4580836b01150b4e01c81f304ae042408b841b0e0600e49c7819b096220a416a875d002200645cb839915d20dac3b589871d1e2524958821105a61a54595808726ca4c240f7807a85d7405437389aa85a71c0c20c84170ea21c943c587a482130edc084415f8e0e4f12084c10904ae00e49c781f3033612c441484690ab60b4c5e58a2d02be2cb449e8bdf03aa0f0c5cb873125320bb44d089ed048e) (q (ReplayFast.packedGroup 6 0x78c5ef81f109622f9c0b28b4707920dac3b7898f230204ec4f0821f1082141c0458ba70d3a03fc38284410251087e20a84b1043e215209dc4151d1a147c09d88550dd6091a092c0cb003a051407381e317be07c42588be7007205942348461082a016c1298b4706d609ec4208bbf09f61dbc4c79181024a27845d2813f0b0a2e9c2b19088824b075c092427b97be2d1c1b5805b0962059433b885500e6153c4f088c90a02141c3b78ba7131e03fc8c0812884a70ecc07341f197ce20241d98b4683c7051407387470072059400e8419082e006420a906d234a39ac26c805b1cda1c943c5879703c62c845f38bdf079e094c25780cb201e04fc12289e1120207c44048807100a2d1c5df8bdb0f920c049b441f186e21dbc4c2898f126646043ed86b702521a7456380fd03e22972129c54f0f622efc40384b083c7107401c41658832105430a81e281cf00e420c841502ca039c0f1c90710ba1af448085c10c622a82073c165003a00e420e841520da136407687fb17ce2f7c0738be2839b1e3493c4165803a03b43fd8145007211a420c80250022118420a861503c6213442883070dce1b8400081cd048e016c0b28ba500e6161433985e30c2608a41d5822704ea422426c827b04a60b4c5ef8ba717c62a542ba8a5c84a72c145808af114f229042fc825314f602fa169c73905562a945508a9114724d4c12942ab86c215da13dcc0b17ce2c244a28aa884eb09d45e985bb14e109d613a8a590ac6295213ac5670ad22e8a12bcbe7174e15a452e4165803a078c0768851109a073412b801d01da078c42881cd080205920e6c40d01d9059600e80ed03c6214442683070dc21b9c00086ad0832105436f86f9271e18543fd8145007211a40088023048e4d9402d80870ab60eac077937f09521c3c3938537028e043c07d81cd04f609d460389ed145a2c040b281d3179509d607687fb0ece26144c791d51266460413a82aa84f72b0c56989c1155a09ec50042ab97a627d41748a7084eb4fbc5f98bc304a629820f1c01d01da051401c846b08c2078c13a884b05f61a6c33b808b00024d94362828d13ad09d601c8145003a03b442786e704ea147c08b427580720074076814503c6213c375824700b61b9c9b287fb022e141c043841d0f5e09d212bc0390022006420a807b1d1a46949408247882a469405c80b70dce4c5a10fc6e7203d086620a91990071078e20a85b703ee16d4254839f1d19051601c841d0072106c5c54109883e2e0a05dc46908c216142c5871503ca14e2045c6770af619b200ec039003a022c05d8109082a11ac34d91bc821304240458145128600e400e8c250c6e02ec20c801908c2105433b866d2196086404c81c7043e1fec41c84ab078e078c16d863b0386072c11b8073048e02da11bc93b13a9087e007825707ba087a10cc01d011619dc08480bb07d208643fd85e904ae087e1808952843312c408485790e1607b4045801d0cda19dc0a28039082a086429a8073214a0c6a10cc109028a022c235801d01761a6c2348237043e4d940b9c0870ab9042604581451286007405d84690d5e0aac2ab88df0962215c0b98108828b022c235801d01761a6c3ae80390832105c20a82190d5e12c442b814507ba0aac1bd817305a6185433693630af61a743f087250e4e1d3c08b901f09b214dc02d810f05da2f2c5e38767131a25d436942ed85da2fec5808a6913da1b4c1b191d118f225ca176c767131a263c4ba91810da627a453282e986e247420e6cbdf13c22efc52e8371039a1832169c01d0176022c235869b059700e420a91bc8557022c235801d01761a6c01c84150cee46f210cc0bb0116007401c8219096200240078bff180e2f8c1ee82010c6e1cac12b895326f20b5418082370efa2a9426c851f0c96294a12bc00f00120094008837b06e64fdc33b8a42843308640088019046e147c12382f700f5091e045801d0072105412391a4846f022c00e8039082a08dc705824785ee19da11bc08b003a00e420a906d04d219da10cc8390ff600e400e808b017608dc235869b0eba1064008841700321054123825709b216c428f85070b6e000405b805b00f609d415591bd0c2a19b413086130fc21c94251821916a629ac51642198e620862155cbff180e2d5c5188bb713e24c741b580ff03a244f213acbe3168e2f7c4f08a2106d6074411a42578072007404580bb08d61a6c08bc415022e422a10fc08b003a00e420c841520da3a342dc86770cda098410f424783ee007404580bb08d61a6c167423788d61a6c187833f06921c5c9cf82d5033608c42db82cf044908c620a939c844b105c2d88a4b095d066e4a9800e81771d7420b879303b2066c05d88a30e8e153c25789351d7502ee0cd882b096202ec045801d0072309440f8942833702ec1f5801d0eba106420b85e709621ecc0a2c01d011600e420c8417082a0d341a58e6b0cee19b430987e709ae00e420a8e63087a11047338e2f00e614da05dc75d0f260764045801d0072051405d8af515c2107c5748225105a066c25842258e8e228c3ae879303b2105c2a783b5095e292c75d41d98832105c497419b95fa2074578414587662d4a05dc08b007202ec45183b3095502f63dc85be81770d943978039003a07cc0458419082a0d2c05d87fb105a222c5a7898d1cd625d433686130d3a) (ReplayFast.packedGroup 6 0x9ec08b416580d2012c007808b003a00e42348419082e118420a8165028607940fe906d24ca1dc42c3908904ea45d41df41658096003c045805b0ff601a40e1801d0eb600e420c8011082e00642308023082a03bc606827900f60e0c0b2906d1cd613643b985b70a621c94101870b0ac206bc2028285046e077c2be833882cb004400c804b001e022c03d801d00721de44d981168117007401c84150115012e034840d0095022e8d287791d19012e234802300d207d40f581630402156c0fd801d0eb600e420c84170032118420a800901da28c45e78a6d07ba012c187874306763e248ba8b3102ae022c285840f176e161c2b2814c8117004401180f1176a3bba025ca3108d2156c00e84190022105c01180ef160a2a1c0258b9b22ea47145984069803a01a40b283bd011505ee0ef84ab10463092025c01d00721cf439f804a829b22748384069803a1d6c20a8039041a078c3bc8e8d0116004400c8087037a01a403d859d04d226cc0004069829a00740f18779007210543ad820d0832105c3b887250116021c0de846b08d20e943cf87e30fca1dec230817b00d20a6408b417b9fd2041c072817b0375053620a8417003a078c3bc875b0072083420c87710e4a022c04381bd08d611a41d2879f0fc6133c84487e1105e20c41db83b11d1a1dec3fd801100320b9c9b280b513660a3c04a807b1122053406580e5127e0b2c16782d316862cfc2b28a4885a70b741b38afd17262f1c27793a2859f2a44546856514710b2e5ff8b5705ba2a9213dc5df0641078e00e82cb03c60a7c20241e3882a00e400e820d0eb60b2c3dd8419082e41b43b98725011611ac234869b105e05d61d2879e81c70bfc167408b803a1d6c01c84690832105c011841502ea1cf40718827107a083439287bb0f2e059c045846908c2105474687152372078a106ce6b0ef24e72071c20d1cde0834258801d02ea1cf401c8011003223a416983b304f6289c17f934b00f64f1c5ea80e285a72bac15ec29312ad09ee258801d07660f9415e8253807212ac612880d059908369c6801d028a05d20f9ca29141a203451a4175803a05d40f980ed001e0a6410d41f3807210540f992d7054605d20f9c01d0eb600e420c84150ef239ac8e9832a82eb00e420a91bd02ea007401c8779022d078e2c29089037209d20bac01d02cb03b40ba800e828b1d6c3e441198542431a071c20d03be02ee40782cc81171de48de401d8116059417f80e30d261fdc0b2808b05fe038c3498119003a4c2404380ba803b05940a2808b05fe038c34984190e8a179432e8841003a00e40088019082a01ec50981e50e2a160c11840bb823205940a2808b05fe038c20c874510824e3c00e8039082e105474692030e4a1ec4458852f0176260208cc16501160bfc07186930e8a255c47840e382ca022c34a801d0116051416982db05d200049b2934b04a60e7408c8011003201ec16984d9028a1fec00e88510a3e021c0718b5716a62cec57082ed1419038e0a287fb05a6136408c830106ce038c5808b97180e4f6c51640e3828a1fec16984d902320c041b3801d01160ba401c863d0ede261c4a480e316122c14574878d21b1038e1b381450ff60b4c26c80390c7a1dbc4c38e8f003a21442d5811901c62e6c17e8a3081c71cbc1b381450ff600e431e876f130e3a3c0b2808b08d2008c958821111360bac0a9864504f6058c11980e303c607cc16b80db14010c065508aa514f22a244fe82ed9ac64f6a174c011004616dc42881fb03ea14e4077815e84a70b6c16981450ff6022c00e803904a616dc206885084a74d94043829d04a60efa16dc08b0fee022c34a81648233059408c808a85a7022c0b28695022e00e213dc165028a022c2348023063243c40dc423184ea4222112c9fd141a0b74514422183e6089410f8bfb18062ebc1108a64844b2a845468aa9147208866b19340843f0b6416e8ab483e72a2459d82d7157905960a287fb0116007401c846b08d210640118165109e2134100823104420ec41d5839d03e6059c3cf821f04f617aa10fc3b100221fec10082210756094c151839d004611a40b384170c2a2a5c2ee936701de087c112871a84a70e7401184690762059c20c85ed02a61d2c30a821f843e094a118c145003a0594426884f011600e416d82d303e70c3c10087fb08d20ec4872823104a607cc10fc21f0e521cb45cd42318e2e0c3c112823085b7106438792b30bd60a7c2f242d3828a00740b2884f109a08043fd808b007211ac2348419082e008c1d883ab073a059c3cf872504f71c9c3a5825303e6087a129c011004603dc234855d145a2c045cb8efb048f036c13f421f873a07c45748b0515ba13d49b9840683e30ec4008802301ee11a42ae839d02ce4fd44458365130a261c2fb8e8f129207c417e857d0e3a2c545cd83db27c62dd20f8ca09253228c20f1c5fd269505960a2808b08321d143e185ed052600740a283b301ce022c3a284190f8617942f687c30072004400c841512ae16dc0fe89951d19051600e814509621a341d980ec828b022c00e80ed0e8a1a4c09488f0827728d45168809141904a614e8f1e811700e420e808a824b202c605888d1805039e2f388550961022e0a280e70e8e007420b8bdf03e212c404587c5095d022e07383b3082a00e40928e8d09b2032c00e814501ce))))) (q (q (q (ReplayFast.packedGroup 6 0xd941e182d70565034601280110eba1e4c0ec8227074e2e52060c0871e3d02f620b84150a66080c087915909ad01ee03d8827105a20ac022805d0c2a1d743c981d900a6106420b84150f661f143df83bd273e0b5400080bd08b601d475d8011004603dc7238ae913aa28545cb8b8706c6507a05ec2d506960d2419f86150832136422b80b3053a0a342f6826d059202f410f878114e901ee022879300a611a403d873d11d21f3c1de833f254e06a4293934280f712c4022805d0eba1e4c0ec805308d61064012841500f6030422b807500ee0e9c1d983bd0bce034490b857d02121f3c2df8745099a029c33788170549042601180110eba1e4c0ec80ef0832105c72287b88183011403d80010166021c1d98053082a116c022934b09621d743c981d90bce034428d81fd149615f47df40bd97f62bf405d833280f712c4022875d0f260764029801100460b5417d939f0bce228c03d852901ea0a5c1de80d10afa3b9a03dc75d0832105c20a845b015a02f2022c29900a6011403b80c100f503465148a2d103e2832060c33f069638e4150826c808b01740298415008a228c1a6833f09a6022c06084571cce1fac75d854f09c90306029808b1146105402e875d0f2607644fb8e59273e185422d8e2f0d32148428d82491c7229e454889bd1542021c1b1941f0219022e20a80750a46116a022c05d0eba1e4c0ec89f700a611a42308415011601d422d852d0a2e14a40228e590f76030436d8a17138e161a022c08b00a6105403a845b0a52145c296875d0f26076421d84190032118434c8697268e432c06087bb008a4e7a060c4b10bce0f745974045806611ac20a83110612389c7318e2f253e011403182491cb638e443a8a7d14f22a345448aa114ea0814043885b06ca120c15483cb021a03440ac80c081171a6404540bb8df62f6a045c08b0f9a1d743c981d90046004407a83bd02f60432045c75d0f26076402e89f708d6106400f84611cb21ed4816405d80ba20a4034c6971db501763ae879303b2014c20a845d00ea21ac02e938f114627cc266822b086640c4034807b8eba1f22034c023002203d47ea857d021a021c799405d8e7a209c3af88e880a7059400e873d0eb601a401c8415271e27cc3cb8053234a3a34045877f00f616b45ea93a703da14440a6805d0cb2071c16682570ad2042202ec023082a00e48d2813d002200740458e8d0efe4e9c07880690b5a053410081ed0b6611a40b392a108d6118412981f30c8e198435f80bb180627a454e87d300b902ee20a91a50cc2191c74685110efe4e9c95084d9017645b42ef901e80bb017476740bb8afa02ec4fa8aa917762d6c5fb8b9f16120da418f40bb8fa620347be8a4902ae2c3203dc023003a1cf43ad938f13e61e5c20a803900a6469409e808b25423a34034801100f6053405d83e5167207ec0f582750a164d0c07883af026205ee2be8fbc82632d240f38567146902ee01c8415029a022c95091a5027a3a34034801d0cce196432680bb03d609d428581c7059a159c0ef40bb8176080c28c82748177070c0f2870b017627745d18b1d17862a445e9805d06da1d6407f93b9061a0f3c11691be8177105443088cb101e27d45dd8bf700ba24c203dc01d007211a423093bf0b16142c0f583e50cb202ea029c069003a11a4008801908c2029c098807b14fe0e0c0bd82190cc21de425881a507ca014c0f5858a834b12c400e93a70402094a029c17b003a004400c813100f629fc235846100a61afc03480ad01421cf43ad938f13e61e5c3c581c308d2009420b8023027a09843bc816709620f940f58b6915661a243db8aa70f1105ee00e8011003204c403d838300d2029c39e875b271e27cc3c2883d0f62246c792413180d2007401c8469082e118420a8bd503ca050c098858b173a08c20b2c01d00961cf49c788e8827b0074025873d00d200e40088019082a07d40f781f7027a12c40b28ae7045e01ec1f290a511d1059609e84b100d207dc0f081ef03ea0074025873d007211a4008801908c210540b2807b1d1a1dfc85288e90b16053413a93c30177077c05d84aa82cb12c400e873d007211a4230838314fe0f94474834910ca161c9e1817a827b01a40fb81e10096007401c846908c2105441387790b161c54118404b80d2007401c8011082e0064025800f0ff6022c02d816503de07840fb807b035e1de43b88661027a077c11b84fd0349081e1038894835f01a4025800f0116029c10c41a58072071c25587df046d0596025800f011601a400e875b007211ac23484190022105c00c841502ca0c3c3a18725035e0694836855b10d2050c03d820d0f3e0f8413293ab18420964087853084cb012c007808b00d200e420a81af20da00740b281a510d21d6c3a18419082e0c3c392846b08d208343cf83e1002200640a1807b014202b401180f10a16078c10e875b0e86106420b830f0e4a0de4235846104de15241aa81c0841b012c007808b002200640348039082a06bc836814300f600740b281a510d21d6c3a18419082e0c3c39280a7014202b42358025105e45d41f487e10c121a6c7fe8287043a0a920f1c46908c21f8c2c241af82ca012c007808b00d20074234801100321de40d7807b04ca4eac181839e835f0074025800f0ef21d6c0b287430832105c187872500d2022c01c81372756) (q (ReplayFast.packedGroup 6 0x36c1a78005271e11ac08689f3073a1e7a002c04508d2155c0028e76821b0eac02280db01da21343a88307021a1a549b2410d808a1d44151829d24a9036e02280ed082a036c3b9877108b1036e02280ed0276211c03b85d10046004407a875b08d611a401280db027a089c1ce879f13e6391472c83b10afa043206dc46b1436197c34d40c188522a5205dc011004629ba034c419082a18642e0843280bb105c20a88df07320d3c5e584db24462eca029c2dd227101365e38b4305ba2a42022c053008a017405d804d09622d941f2866500d1013605d804d00ba036c93880c10f76021c71c40c18182013209ec4190cbe179209dc41511ea116a06dc053009a1a5c06d8131810e025a06dc6972452036a073c0e710c2049644486330c3a2fba073cbbf179618cc54840db81c60132068c0871e3502ee1da804d80ba011402680bb0766039a05dc0db009a034405d805d00a611a4011883f024a0c441a68349273e43947298e4d05aa4d2c000807500ee38fc0b08109044a06540e989b8824b036c3ad81bc81b7013402e804509620ecc1f2404d81a201140298461082a4e3c06d873d0cca20ec02687830dda1bdc1a182f50e31036e02e804501b612c41d98b6481b74e3c20c841701b61eca091c41508ba1bac9a54109943a27740e88b4281b7017406880bb008a11a42308abb06a60d643b080db262e06fc13a8e6881b70bfc9b240d18d2e03449c6814481a3017402281250f8612c205dc05d008a014c234841708c2105406880a708b602ec3b0851501b61a5c073812503d612c42c587bb069a135a05dc05d08d20114230858501a2027405380530876036c34b82a1052202ec08482751d823d7c817810f90e24122084c41508b607ac0f283e501ce12c429089028177034405d80ab20b9036e84980bb882a014c06880a708b60174022846908c24d0c3a385210a12161406d84b10176049413a86972131036e029841508b61ec43e08e71083239bc2f040d180ba014c008841700463c649a18747011603443ad8521095a03bc0ec87b11f11034678c805d268603440568053008a11a406d83030961036e5b2934301161d1c008841700461fec09287cd0dee115c72784ac81a301740228053082a116c29080d101b612c409283070d2e4c2206dc7c108224c22068c05d008a014c0738b6509621f0404b40bb896211a42308023082a07ac1f28b65271e19943c1804d0a2a11741a283410f2e161405081670381025e20a845d0dd64c2202ec3b900b901ee334886a80bb0ef40298041008a00440118415076603bc02e807b142a281450689b50e760d7c15f80d911de3a3c8c08987012e016c091922b13f22864287826a812f105422d845d0a4e1854516813b1115017602e80530022008c077807b0afa025c09884b0812f02ec0298023002203bc03d857d00ba1c441d980450ff611ac23084151f4e0bfc17b82e70d1a1b14581865f0a4e3f04329845b0f0a162402d835d14ea2b1c5568097159502ee0298023002203bc03d857d00ba1e5c3c583b3008a0b5409884b101762c1c0688109021e036c1f881ed1f0902ee258857d08c202ec34686cf16063efc7e08653282104c63d88fbc821f2d4c57089cd0e5a0d9415f84f91d1e261c3b686150c2222d2084c10916a62b8458689cd0e5a0e4c13b82be82133024084880916123dfc4fa410996022cb439d889b04ee0e4a06dca691492202453840bb8afa00940088c0316522bf45a789e917261cec1af889b03a2293c47387fb0d1a17dc5578b030cbe0e4c05d822714ca07b47c0405d80a60044011805d01b603bc03d81090afa3912084c023002203bc50a8a05034626d206dc07503fa4b9203dc51b0a9e12a202ec3b3008a014c20a804d00ba12c409d868d00f6116c294851b149615f434b82ff26964c242d9827e80f70ecc022804d00ba12c4346869700460044029807501de0ecc022804d00ba12c4346813b242e15f403d806908ae3eea03dc045076612c40298075027615f48dc8023002203bc34684d905fe1bcc03d80a7116e3ef2068cb9f172e202459d407b8832105c9b285bf051a10b43dc405d88d6106420b84611082017486f87b280bb106420b805d06ae1eca02ec8410ff601341d9804500a6106420b84150c2603440f685af0b6e16d402e84cf08b6232403d807701421d144f983531cc20b4411040d188321054309884100a6034422d850f01b60bdc9a580b90f760a841a3826c81b7014c026801908c24d1c3a284190f86461c9a540d1883210543098841009a014c03a807703fe03443a287c3057a17b2068c023002203bc4208053004a01ec113866f0a3640c4086857d0f863f5203dc41508b2116c03b866e80bb1054056929c809b1d6c39e89f2808b011402e861500a601ec334864f1052196c33282ff0de603443ae879303b20bfc1de882909624e3c4518469001610541d380db21aa4e0c0848913009a2c044108af082132d84540404d92262c6c0268213171e2fbc278833281b71e4c3ae938f13e61c9c45191a903b2042406d8a051442283402689fc81b71d743c981d9271e228c8d489f30e4e042408784690046059c20c84170f72004407b80db048e2b8453c82d71559036e7d580db16e9043e5748b3b1716013454440db81b62b4456e4109971e2be45928acb15322fbc5a58a61144a) (ReplayFast.packedGroup 6 0x34c0768523008a0044011806902be0eac077406988d2002c022855b01a603b403c800901b611ac34d840d0816043403440ed808a002c069800508d2004401180670762156c254808b01dd036e0058005008a11a420b87410a42024e2539307095901e60058005008a11ac2348025002211845e78079180e1d041bf809317fe034c0d4852117c204e4419878700ce2fcc5528715181e161435f865f160a089c42f869f17c6084c81e40d3808a012a049c045000a0dfc42381a9009501e6022800b179e00143b1801d00f201ec0458aa513e20dbc27f809301a62f8c0ad898d131e25648c080db0c9e2fcc2e180ed075a20646108a310a12032c0e982bb176d03b60228aa517c618cc3958b050426175206dc08b13e2105422c845d0a12016c5db93b703a60972069c4190177196c28e4093808a002c5e780050ec6007403c808b13e213fc03d8aa508d2156c1d68b0501264a5c5ec8a370c2a189c4bf8bf281271d8c022800b00f2297c022898f129e00140058bcf0ec6007403c808b13e213fc2588837181e217c2cd40798ec600740058005008a11a45ff86af0126136429189f106e201e405d83b10ab501e63b780790c3e2a9432b8bf2817701140028763003a024c29189f10a122edc0058bcf131e460405d8b05075a308451880cb03a60aea05dc04500162f3c3b186af000a0074049852313e214245db80ff04ba0dc40e993de81270114002800b179e1d8c00e86af096221340338b0506ca1cbc5ff87630832105c20a84590116116c30a89f100b601dc44584ff154a26344c791db23024744536806b176e0e3406584ad0e9619bc5f190cb04260bbc56b406b882e10542c084ce80cf11a41d6855b1031002e1d58045000a4f2c00e84150a36116422d805b00ee024c00580410176002438187fb1072019c5848afd138a29e4580878d269a13b44c28aed126644ec48283d51481019e02280052796007420a851b08b2116c02d80770126002c05d8009107200243fd87030082146c0698c0b13da1e34035838f00cd034e00487fb082a146c22c8615029502ee20a851b08b2185402093cb082e301c4f88b0509da2edc37e84cf01da169c3fd84a901964fd2049c61504020c1c42582b70c9e196c1c5800901da2fcc5f18951154a08b41558b04801700149e5801d082a146c22d80770082011423580250022002c55089ed00d60eac0498b0112c61a6c1138bdf042640da035c417019612b4254874f0aa22c040698a2c8017011400293cb003a146c020841508b21854005806b04aa03b2049c011004603bc7dd406b808a00149e5801d0a36010420a800b01da1fec22d8077154a01ac1d6855112c62c142548be30426032c386406b808a00149e5801d0a36010420a800b01da1fec5ff845b00ee2a9403c8985126627c4607820108d2008c518806b02ce2cc4637879114ce15849ab8a6d275a2b5a035c045000a4f2c00e851b0082105422c800b08b601dc02d8011082e008c03580930e9612b41cd80ee81272a945ff8615083210543378be3180a184c3958ad704520b647c6406b87ae00149e5801d082a146c22c804508d6118435f94130d8a1924178869b0002098a005c201279620e425880090b7e16f44f885510af21ad453681c52021001602280050392036c005806b0c2a01143578093069e053405d8b9b172e1ca43b3898712924a641cd8b14817701ac00580db008a11a42ab86af0962024c1a780bb07623ef430a849702b228c451682f9080d056635780d513da101c4f884b10e660be20abc7e3152d053606d804500161abc258840d01b60bec00e806b02ae115c0a6415780d6002c06d804508d2155c3578093069e0ec405d86151f8a15f450a8a2d26aa07c4502409382ae004401183ab0125055e06d801d00ea0bec0fd806b246a0536105810c828b2e6c6038a6d13e228c407e80d51f2d043622b934a81ef14cc8ac870a81b701ac002804505f620cc0048b9b06fe0f742348419082e008c10d819b165e07d40f58b1301762f3c4f88a3102c629b427980d51f8a3de43ba81570ddd002e00284690015024e1d880f680d7001402281c9000a036c086806b106620dc02284690aae01a40a9829d1e5901a603490b480d7011425880930d5e01ac10d410d81b601142348011004608040fd81f50aae03c42068009173627c451880d51f9d036e002804508d2002c50d8045000a11a417d80db00160804357840d096103ae20a8f8a81b7001410d801d10d60a8c002821b008a036c41b897f00122a946038bf30c4e3c7206dc0050436011423481c90aae3cac1d584690022008c1d8839d01ee03ac1fe4005808a03b400288491096007406d886b0d4a15fc08682a31e390436002804501da212400e80db10d6212c352857f213d036e02280ed000a212400e80db04020bec9a5845726ca04340208087008a11a4008802301e2157451689b5142a13e495d8fc6827b4aec95e8fc6821b0eac002804501da212400e80410219036e002804501da212400e8041109611ac34d86490756036c22b83b1021a008c00880f508d6118435f8a2d145226d450a8a35140a289427c80d90d3e3f22086c023002203d4022846902d615f42ae8fbc81b7001417d820104150016022804b008a03b420a800500ea07ec22e813b109a1b9c0914005808a03b4206804508d2))) (q (ReplayFast.packedGroup 6 0x2d4c6058bb3012a025c91580d9076e2c0204bc78d0792106420a8895126646d434e860b05fe021c5f780e10d6e2b4a04ac011004603c451681d101aa3e1a034c01d082a006422c84d908ba01d4158812d00d101760058045000a025c02e8a5114ba29245368a6914724f3c98f89f9076e290202ec0050e0e011400787fb01fa01740e5812b113e26440348b97180e302c4d68bb280d30114002800f0ff602bc0048b9a80bb0114002800f0ff62cec59f8b57135a2d6a00cc01d008a00140078469082e105437586e7003201a402e88350116133c04a936502e616e204bc045000a003c3fd89d513da273405d89f4812b00740208045000a003c3fd81c303ee16d40f68145012a025c4ea89ed139a02ee4ec88f31371025e0228005001e1fec0e18145012e285450c91ff13f1025e0228005001e1fec0e18145003a105422d839f014e3c942b883d5012e2cec5cb93d31705025e06a8fbc812b2d6c6058b9f146a4f3c4fa408b808a001400785b7021901760228005001e1b8400e806900321bac373800110a23c3402e810d08ae025c0028045001e21442348557003a10ec04380bd1eba01142348557004604540f78167211e3afc7fa802d033e2c9a034c019008a0014007801d0dce01a4045809500bb01748454095808a001400786e708ae04c2045c045000a003c37380798b4e424a034c019008a001400786eb003a1b9c2348011004615740348123021a01d407890851f7a404c24a811d13a901a623480450aba0074002800f0b5e01a4234841708c210542c382030a2e488a034c005008a003c428861b03ca03dc272908480330114002800f003a1b9c00c8457012e0a340028045001e007400c851b0dce115c04b86eb021a022c37080870406064c14e8469008a156c8168069214211a42ad9051208d01a60008f6c803300740458045000a003c3738011082e008c00c84a709523dec0c180e2803300740228005001e1bac37380010876006442885b50b4e105480c909920ea3d8c889908a80330114002800f0dce11a441a855b0312038a005c00b0032196432d801c8033002c022841700321d2c05d84ad00d202540658079008a2ffc002800f0ff6105400e885717f6010437e845b0e5227a45d7805b071902ee0228005001e1de49cc801c80d3106400c874b082e02548ba84ad0196002c30a8045000a003c3fd84150096022c22d86630cbe192402d885712c61bf405d8069017e2a845468139137901a60228005001e1fec0348b52817f0b7425e40bb800a01145ab8aa5180e2edc5f982cb13e228c411681d1041102560058045000a003c42780798cbe012a012cb9305ba2cea00cc045000a003c3ea800b0832105c02586630cbe192442b884f00821bf45f880190e9a1fb48ba878b004a01e45a98aa117f627b45d98b2d17de0d9c07f830d08ca0f0c116913680f3002c022804b0cc61854002800f0ff601e40a48a8080f31ca4022800b0c2a001400787fb24f202fa012cbf1008a001400787fb16ae2e6c4f88aa5180e2edc5f98b3106d61cb427c870901fe08b4186921e803301140258005001e002c32f8857109e192403c8095008a001400787d50016012c33186490cbe215c42780410dfa0e1c03c80190af21e7405d401987c60c4423580250032118401186c304863bf4786409587c61e74022800508d611843fc86c3017607b41798095037e4c441aa82e7059102ee19b823280f301140258005001e002c32f88570c9211ac230841500f20efc04381f726ca3c4c14982e705123c043618f051e4204047d28ed480f30114005804b00460014007865f10ae010400880f5109e1f442c882a305320efc0fb80db016a01e48a08ac5247a3be47708f270ade3bb203cc1f70322171c2dc400b8832002c20285eb02a61c9c3a5874d00f2034414c80ba81a300740228005001e215c02087fb109e1bf420a845d00b61c4c60487ab08b2136443583a505460c0478e863907fa2c044f681d1042902ee0028045001e1fec00e8857109e1bf4020841508ba016c38987ab08b216dc23490bd0046004407a886b05460efc0c881551e120114002800f0ff60b2c16e87d914f901e6005817080d31ca459f838d1399002e0228005001e019c0058469217a0a7478c4067808a1054033400b808a1054005806788b2012a005c41922620114002800f0096146c290869510ad00260228005001e1fec39487090ed60dac4e640058832001403c800900d2211c00e80bb00d201e40048847003a20dc005800508d2118420a806708b214242c280ed01a201a403c8009108e007403d800501da07d420a806708b2142441b800b04ea0534073814b810e3c72076c41500f200240348847003a019c22e800508b21424005807b106e0114234855b01da052c13a814d01ce42420a6c00b08d201e40048069106e1184423801d000a105422c85090b0a0c1c20c860f0c160d5436e800127d1052e0058469008a156c20a8079001201a4423801d00ce002c234883708c2001422c85090b0a423a09cc729071903b623484610b0a07ac05382751e51019e0028079001201a4423801d011620dc183800b008a11a423086e701da156c0338509021a16140f58275211d019e234855b0022008c03380ef095103b6034807900121b9c0fa80e280d30ec403440db88ae02e2034c0050016) (q (ReplayFast.packedGroup 6 0x3c3fd8bbf012e2f5a057c3c7008a001400787fb17e62f3c04bc1cf227101ee1e3810308d6002c02280090d36001400787fb163a2c940e785651d0244e203cc019008a0014007801d0ef2105c20a8059099e10643b880090046214c8ba800b175e2cfc5db8a8d174e2c6416e83c706ce1fba02cc005008a0024007802310a6064c00c801d0ef21dc43ea8469082e118420a85870fc62e741a689f28047004400c8045000a003c00e87790ee21854235800b00121a6c3ea87fb082e105441880d30ca6010409d8e6f00b627cc03c878b07aa008c26785610b4e1f7425389a91512009459d8b8f119a0d9c02c4023808a0014007801d1062006403d80d30ca6010409d805b00f20f5430a80090ff62ebc59f8a8d1756008c4ec407b808a0014007801d106211a423081930966163c00c846b0016002434d804b0276194c020805b00f215a484c4079803218540048045000a003c3fd8b5b18062aa45fb89f5078e008e16e822d03962a7a008c0110046014c034c46b00160114004869b00320014007801d0ef2422a029c045000a003c00e883100321de4235800b00121a6c20b841500a601e426740538926124400e80190c2a00240058045000a003c3fd8baf176e2e9c5dd841f0eaa1e3401c87a30ca626745d5869f0639008e008848f032600640228005001e00743bc877108d6002c004869b0faa1fec2348419082e008c20a80d310a6155c329917502d239fc73e8fff13e61f8c26790b1175e2cfc5468bab033a065c0d080528023120c259848f032600640228005001e00743bc877108d6002c004869b0faa11a4230801100d220c42c780d303ee194c02086bf027646e473789f30f1601ec270849313d226f44f289f513c2025634f8e7324a101ee81090ab03323daa034c4b300320114002800f003a1de4235800b00121a6c2348461082a155c2c390a7210212d485840118966123c00c8045000a003c00e87790ee211ac00580090d361f542348011004610542ae813d1cfe429c84080f113e6137425a8039216201040f1406780320114002800f003a1de43b88469082e129c25680e50ab60176020804a803b002400c800b0cde17c402e8067003a00240228005001e215c21d846b00161a6c76291b91ec6011c13e892b110e3c7c84980a70b4e4064802909880cf0024022846b00161a6c20a907480bb00240228005001e215c00e841500b6116c2d8846b00161a6c849401988d6002c02280090d3600140078469003200e4033939b217a01742938433216901760338045000a003c00487d50016106420a885710a61dcc034805d0c1e182c1a587e113e501a60228005001e019c2348009003200e49cd90bd08d6002c34d90b480bb03044768beb0c5e2a6200cc0450876012a004c0450012006402e85210095017602e8066803301a402e80050012042c3ad938f0016011400787fb082a012c22c877313e61e2c03d809500322e7c5c58a8917362cec50a873106ce11c200cc005003201ec04a80af0046045400880f1008a003c0048845271e1d6c025841500ba11643b989f30f1611a408584610a2a16142ab87fb01761ccc04b8b3f177628641b484708177303c518885f01aa3f2a057c1d303ae283204bc095271e00243ad8045000a003c025841500ba11643b989f30f16117402d84d90a2a0064422810b0ff6025c5ad88cb0d8d025e1b493b7097e225a04ac045000a003c004884500f61054025805d08ba016c22c84d90a2a006408a87fb16862e1c0848bcf17462874399848301aa126425c93b080f71054022804b00ba11640048005001e11a4085846b271e1d6c3b9817513e501a6022807b0095006600c805d80120114332804a80330114002800f0012211408587fb082a012c22c852d0a2a14844f889dd13ea27644ea873306261e344cb87a280134e3c0058045000a003c3fd8415003a01ec00c845908ba016c03a805d10a21d744bf8069012a00244ea89ed139a27844de8633263e27143a789f30f160522004c01d00f6105400c845908ba016c03a805d000a0114007885112fe01a404a84d900161c1c04b8b53116a2d0c59d80090a12263c59f9181276e074c0a58a0c812f007403d84150032116422e805b00ea01740028045001e21444bf8069012a002c04b81d7179604245e18729076e218a04bc0050e0e007420a845908ba016c03a8069012a136404b801d00162a84092901701d63c7204bc045000a003c3fd8234812b00740058005008a2d5c5cd8bcf154a301c4f88be30a12075c31983670e562edc07f860c80d3007420a845d00ea11640028045001e214424780f70a6611a485e805b09b2002c3fd80690e0e10c404a898f015e2d4c5508bcb14d22fbc09291d10eae08b473d8206812b253c8c08045000a003c3fd8417082a04ac07d80fd09ae049c52c4069803a105422e807508b20014022800f091e11a485e800b13da27844de86332121017600e84150032117403a845909b20114002800f0ff620d4158805d13aa27b44f889f50e660734004405d803a006402282b1001601745cd842117c5017600e841500321164002850f0562117403a805b09b201ec005805d16762e2c5cb8a89170619ac98f81d115d20edc50a405d800a1c1c00e807b082a006422c84d908ba016c03a8045001e20d4158850f0b6201742db87fb00d2) (ReplayFast.packedGroup 6 0x7400f810e803b011c00e810f8522043c088902a821f0494785888311f63dbc08741259d622f447cf41119d7a411402f8fba821f47c475e410b9e023a2478b802b049211147b78edd1c1d02c604980b1205e3c6c1488ff3209102c605882a31e2e4ce477b40b1814e3c0414780b081b3111408740cf80ca0a8c7808f171dd610f40678f1b08f601a4058cff31e090196032809301620a8c0238f011e363c7421f80330ba6036477b9005110223ac211848f168902c60328089016202dc06cc5b3258d02c60328093022201945c48047054638ec7808e391dbe036479180b11dee06648028881110a22fc0928f65019a00bc07ac28f1e0902c636d867901e90196044867900ca02c48a780508163049c032c0650cf202c423d805100d201f47828f011e3a00cc08540b1884a011c03280b10546022405a40b18b66029c7808f1b1dd63c740198f3f2332174c44088eb0846123c879406581620194093c1271d8240bc78d8441021f0a4408741278546049a02fc02b00bd049e7808e891dd600ac12484411d4902c636d867908f60144034807d1e0238e478280d91e163c8c44080b10266230c122869b0b9e503a032c06502230a8c78d4065811219e436d806508ae04448858881110a1a1c46188bf024e1f3434d82a30b9e3c047758ef7024a3c14a0789cf02d6091454d8ede824f0a4405a41259c723bdc06c812383b63c8a088c1990471019622b85b30286029c0328e3901e9033e023811080bf09247cd886d1106033c02f411785463c62088d2931e7d0436830896f1d65030e1489046801f25f423f807f0d862d3404c80c3001d042e12580471f360ab44408883118623ec10b912b0c5a4b02084ce891e3a3c14780824d12de041e43a88c3281904160828ec3020a3acc1258eaa820b4bfc830824d204d040e04f8f1881ff115c3bc85b116a903ee0c483ff040503de25290d081c71b7407140eb8cfa03aa007c00f0b9500964848025032612cc2a9910a81eb16cc3e681891e921a6a077c7c5081a3c42062c681231500be0179142803b2b6c062818b007607940f6801d01dd03c697583b9022503b63e0933f280d039623d80e481d7151402540e788fa130205ec47d017903962a286830095036e1ac8353036e2b22057c47f0cf21b6c04a90df240e02ba05fc6e701b502f62d2853b1576012c06080bd017d038e33c8f3881c31d6c3338655119e051a06cc6db0f8216c499f80d881b7251c903917681b3251c5b885d7240e1f842f09176804719e436d802308fe437a06ac05b011202da069c18b1535034629d847d0095032e157926111ba2fa2060c7c7264102fe0a88f70817b16943e091410dce1de499f884d0936055c4a340bb801a4492057c7cd0d3500160028110812f00140824095800a3f72049c0051f85022e002892680f7001418a4079800a47a2035c0051eb101a6002924080cf0014924405d800a2c5a02cc0052235014e0028a6280a3001431f404d800a19fa025c00508e5009e0028026808b053c2ac40418dce3ce2011c0050cf23f7436d847f00fa0c5401193f90bfe1a6c79c9337282100e60d98050804b14ec8a84023800a19e423f807f28122f0200fc18b0a82031401d817902c6459c0df8107074203ba00ed14b0746456a00cc3b92435004600290fb062a2452007c005047a0904013400b881a215a004c18f25dd00160228011003201140258009008a0014007800b0276215a005c01108d6002c02280090d361054435845b05ee022a00cc077009500460228005001e0074069801100ea04ea008c005008a0024007801110a6006400e87790ee211ac005869b0faa105c20a8e6f13e61f8c267801f0dae422a00fc045000a003c00c801d0ee2105c00480110ef211ac3ea8469003e118403d401180320114002800f003a1de43b8846b0016002434d84170022129c2d385b500d2012c08b813b2372105483a8f632032444c84c4011808a01740228005001e00744188023003211ac005800908c201a400889e9046e27c44fa89e113aa194c3c6873309221afc04a89e480230114002800f003a20c4011801100321de430a80090ff610540208a51173600945c98b3b173e09ac3c683c9170613ac01c8653264e2e3a020c4e100a5008e0088019008a0014007801d0ef211ac00580090d36118420a8a9d152a28e4011883104d62aa4546804d1512107c01c865300821afc54c89bd0d3e1384857404d808a0014007801d004620c45548aa500162a543988a8100ce088c4de89fd06d207443284023808a2a940058a950e62004451c800500120064007801d0ef21dc43fd84690832105c06988530ca645d40358a9914fa2a343ab85c3061a1e3c233899d11ee120c0498a88802300640228005001e00743bc877108d6002c004869b0faa11a420b801f08c210540c98011004601642678079009a0b3c5448e8300f7129c92e84ac80f301e402c8023002200640228005001e00743bc846b0016002434d8b3b1686019c2b289cd09ce42aa026c07900b20024011801100320114002800f003a1de43b8846b00161a6c234841700f6009402684a7095a15942ad818b1e6101ee1b380790206016420c8045000a003c00c801d0ee2105c004802310a645d406986530faa1fec9cf89f30f1601ec18680af012e10dc39889be812f0f1c0058045000a)))) (q (q (ReplayFast.packedGroup 6 0x418a099c0ab014e09c408281351d223d6c7b08f551ea2113c0858f53052204ca09ac0a7015604d48308ec3206221e49f94135814e02ac09a803f27c2416c813844f221221d48808ba1207e0a4483141359d663aac0858eb105223b12056ced51e2e3c740568f0901223a24227824f005a43f2056c9e31daa3c7478b8f01015a3a2401f844f011e4422099c45f0d3a1bc46be86cd20c5023e43990e1011e0ae4782828b1e3d04c623a853b009502f603f80bc825b44045d0412b815a0242093c7b925bd049603e84750a76012c33d80eb030e16a47b983ef15760492033c53b00ce07e496684a1138e2bca092c4cb0f29048e0ca9050822f01f402880e50b4a1a042f0916080cf16949194015947e11dc00a84511c41008e87d8168802b1b8c3018477221e008c70680150582019c46786c108da48ea088c7fb0dc20432085c5d30496296a048c10b014e024404ac29f1e3d02460488111014e025405086cb1e0a3c0476a82051e3e003c7908ba10d4e235c2f888c521de3c7422a86e721ea11d408b40918142024208bcf051e023c6c79080cb1e45024608880a71e0a3b547808f13008e3c7c00780911e4104461479228821f1bdc00786f48217029c7844095812a48a40329007014e3c6204ac0a7012a3c7c8038f18812b029c7848095021a003c71c8f231e363c8471d8f19280e05ac0c281771dbe3bac47f80a11da90256784810f021a3c8c0508f171e3a11240078f211c763c6c71c8ed51e3216d43e08b811dd6067c0858edf092a044478080950605044601885d308462464870911082171f042da800f1e421b3478b8e3b1e3638e401b81851ee6451c3de846308de02545e485cf1e021714125810b1e26013c21c89890661043e0868f230286003c78c85b7060610340c4853f22f24b3a086c06320c503fe0be810e81df00b44ef4093809e024a048c6ff21d5018e84990992146018c78f934b053a40cc0488ff91e3e00047b1901903320a3482582ad040a41447c190a11102220c34388c311f6273c8778fbf213e471c07f907523e2422a048cf1f26960a7481980011e3e15047b1901903320a34004904b21160ab4102905126720244850810d20e9018e84c80011ec6428c8498f1f014e3b140888ff9033e26948f78883213e21dc14e8f631d8a00fc819806301de4892088d09321461504181410f9362459c09781be821b22048e388c321de427a005c5b50f8a002a085c5f508550036010800c820f0a8c78d80cf85460a6406787d3051e0a7c7848f051e021b3c08540e3a20e1fc43cd804a80cb0194071809d1e35038e03280e30fa6041c367809d051e3c1415780af01b1042e15780ae821308fc90a410780ca029404e8f0881c7003c032809d1e4102c604e8f1880cb003c14c806521363d7c82f829f0d9e40bc78d80a701623b02032c2a31daa033c03280d90d9e1f4c15a80f5015f02bc93040d9853e3c02067c00f1e4102c6124925a815f2374354409588da14fc29e85db0d35015e2319314801b003402b40838dce387a033c91507be1b0202bc48b000b001426b400f853e003a019cd571aaa1ff46a9402b805a00c4742401d9bd2379c70e88031bc9004e3b09152801f0a8c780800f1e26007433c847700661b6c3019411119e38e474480571daa3c64015808300263c144c5843b10e2019614c8f0880af00cc78c860308ee01fc02a80af146601ec3914033803a3c6478e829901663a2414c80331c263c12019c44d0ba600cc95488c1118e235448f8e9308460a9c2478999017207b4879402b8cf21b6c86f804b00ce481c0714023a21e015c805825f0efe2cf200ec02b01363c64011802b00fe01ec00e80951cea471c02480a308fe38e47808f1d1e123bac78d819700ca3b7c0588f170b2a174c125803308fe033c10b80f4819f112446088c7118623e448f89670ada108c25984df087217c432040b19f1e14f48e3845304a22c7c09f81e900d609bc1ba81410a9a49a2032c01d1dd601fc03d8f1b032e3e3c0518f091c7214f40e18e75009211fc0b688e3114a228444788bb010a3c5c2298251133607a403584c900ca048a04acef7014200aa032c49f0cf21b744be85b1037601240518b0b058e0b1409a87770a7100ae151802b00c9024e229899a8103092c156912e80cb0a6405a402b814e008c0158f19271e0192015c023238e013c78c8081200e1f3414c802b0312471c0278e391daa38ec7808f1d1e123c5c7918eeb1e3600cc2e9824b08921d943688593033e190c4b3896511d623e4211856d091e1254259855d1dbe2f945e481370652486a032c18908ee16cc22982511c42462a015c7cd0312401c04080e30dba16d420687bd10a6215c2f591150fd22f9419282028047003c789401d8a820252007c299053e045c00e800f0a820254008c2a31da9003e00e800f1cbe3c248138f550046026c1489061020a0434083903e801f007400782a31daa3c047448e39005602bc78e8447171a21cc490842f0be2042423f807f0cf20b0c36486c30dba004403383e91171003e00e82a3084a19e476a8f011c723bac03f80af00a23c6c1478f051e3a092c02486790066028477b93f11182231445088d511ca273c749918f1dbe0a9c79180370dba003a00ec01d05463c2200ec065019e024c058801d1d8240bc84380d91e35007602380890216) (q (ReplayFast.packedGroup 6 0x404c090909508960a4482382af054240b48b4824911a5004e04d8f18800f2f4478d4003849e001c0018070800f0abc366824f05be01c44728007154500367ad8009013e3c5a004c00105463c5a002c005004a003c8454005800a002400780f121250016007800500123c7c5c89092800b003c78f800500b602240914005801e424c00484a1000a3c7c0c58297269604fc7ef801308ae114c087800d0b62157c41d8532802712840c5813f01e63f7c06983b90abe16c476d816f238e003429a40058112002425080131e3e0a5c9a5810d027e1fec002843b08a63fe480c810d0ff6062c83a910d110623ec13e85f1003600642ae400583163f7c010803b027e031c25080f3025e3b6403e80d3043a0dd41dc8c75229a4adc00d823b04de471c07080050a69004e00f80ad1d11002600780091f7e0054013909f1e3e113401280132115009e7df8f1f004a422c51f805b203e004e7378e71002600948458e71011a424c08b8ff8802740640099092802b3c7c0048fbf002a02ac831803f053a0a34819805f2095005684c8025211639bc016805b2032287c08d8881203e1134343909f139e3fe4013801520c5009e16a80d48013002476240138b5a061c06280328013004c91b90931e3e418c83a8047053a40cc004847b0a7601747f9904a801340cc048901920c63efc012908b213206648028881110a22fc34389cf1ff2150414680092096428c01781db019a3d92009c1291d8a11dc0278013084a4e2c014845312d2094404981e90986132478f807d006a424c146820f004e032404381268053422c012c04500520144763804309b24234012906500ae40d4438904d05223c8202bc029008a010c1508f20804b00a4022802501563c82028c0450052009404880a91e4101160078043804a3c7c0559063014e3b1426c9225053a0a348198871209500ce03e8050804b00a4012901b004a003c80c402580660a8c0124033806600a47904033801e009601490a12126022409982d5016e009401b813309b2022478f807d0316018c019847b0a760394028805d0086011406d90a30b323fe40ca8057018e03e40c5807d17322d6463a874901e5015e1f8811503ba22ec870910b20e9011604490cf02fe01641c48e651e0e3972021c53b0b4e0112019c025031604cc01484d90112007c08581b9008616f402b83f10b3234ec1d9855f0ab62ec4019837f25d9015e84e933920ed010e16a84d90ff6044402b845900da32640218d3f03aa01bc0e98c3280df34fc26c84d51a7a482c26d9267108e34e2021c7fb108a210442588351a8201bc6a180431a6d01b626c906c80c73c7c012807d1c9611dc027801300c614ec072805117321a0424687b918e9018e04480251e3e392c23b804f002601648e3818b02660b5426c810b037201b42de810f00c6015c1f885991a76354c6a883b310223552036c089004a3c7c7258477009e004c02c810b238e04cc3fd80570d96427c14e828d20660204825405980fa433c00f8b850a8e0e5c5cc40438e520fb46fa40259f7e009409980ef1d8a030c02c803f011e21b48254025a1263c7c0998025238e41d40ae80731ff201648258ff3053a40ca012c0250892427a012cf1f00fa04cc0ae807300a21a0423d853b00ba125408e84d90112427c7fc904b026a0ab403a804320ea009478590a3110624940574043809e43d421a86ab0d7201b46ce8d9f008618ac6d0407580ee01d414e90330496174c624407380fa42647fc81992672150483a8bed0d0a0a748259103206501b616a8c6b16ba37c495c806d00e635dc16c82dd1b3637841be83d9012e0a0c164413584e60f348c64133a0c60a5c78f40ef9d8a03bc84c408f807e2ea2014c0290546023a014c4d90112023c849829d0051049607b804a82170654085408f8112023a088c00f0221045e0bf811681ff165c09240ed8b6a03b2031ce3701fd015e16a8062803711b402b400d80360032092c6cf104903b637380ec807311f401c408f89b2023a07fc33b12b603ca014c029011e03fc0e18123852e02da07fc0ff00fa1a74054828d024a048c1519033209641447f98193033241d48ef909908aa11d41cb813121ea18043454123854640cc82581231ff104961519062821706647fb40ff853a0a5c0e180b705460a5c845909f0d3a1bc40a9903320c61b3412585d3089237fc03b8d8a81873efc0ae8ff8815f166428240ad8a8203fa047c02925b60b92014c029011e3d7480980ab20ba024475f80ad0bb2220488092610186424a056d02d0542424a047cf19005300a4030cef705464062014c0ad0052023c053810b015e029c74682a10156018409285d911024404225902b24c20a4482241258896416a030c187054202ac053869d1c6238bc7598eab280e049415a8ec900c23b02085c0a7244902be748844b1eb5023e0148f170256112c7444029825600a41518f631d8a023c14e93f32065023e055906280cb1b3c17040618d9e1f4c05782911d6100a6056802900ca018478f4065a00e3c7a030c1851c7238eca03806480533b540958e89007e3c5c76f811f0052042c047806080cb0194791410b9daa00fc784887f00c102b60568ef7202e042c05b829b2031042e0549009021604cc800410b8216400c148901882670a8480c40ad815a029c05581330542427c7b18ec527c2) (ReplayFast.packedGroup 6 0xb6013802e8027004c010c027007d004e00082a300260004030802100ca002487b887311f221ec4a088752202003c0168e3b1c723c8450392611e3a3c1402a8f1b1772001425080bf1e4600cc07f86051dd5019678c802785460002010c0010042004c00080610012016c08c401380620254095804700be06140188001258600140368f6f124624ac475887d00d2009c247801301e5009e2128001001e04ac023802d004e38e478080650ba603b478e40698002109402f92c3000a00c4095845b001a0614187806b10ce03a403485b501da49ac636406d801a3c6a035c05f00024b0c0c28f4d000a00c4034c001001e01960958047001a3c6c790856b1e45017e0188f188023017c008405780ae004200bc0170021006e00d80e280c702f4008405d80361ed202cd39500210156045801080a7006c9734023803601ea000c01100460002028c2810021013e01188908097493c0084049804602e2022c01b0095010e0118270808306ac008403f80463c2201dc479002100e602a8010803b007401c8813100e20846f740398072203c40d8e24807337ac4008dec80671f4c2cb928480630274008402b9e36033c79140238202004200fc11f1919006e03f8010803307bc1338bf90a7a1562006c011016200643e8800d0046028404e8a471e423a2479184b300363c4c05284411e1200048f586cf011624a4782896d23ed006e00c800d004601fc02a80a5036a000400f87f280332cd4058400d814a06b4011800d002a0274018801903121f142068bdd200e49d45de8ba5077e03744cc400d814a000404180a1001a00c42628561038606b43fd85af09b22e9426384d30a160064052810504e246946bf8d0b188a35e41b880fd0b4225344a591ad11664a5c06f804f1aca36041e383af1ae9006642c8031001a00ac00c8485016206b42d782e300b24e3c00d4019890a008c2538019228900ae0068031006606b42d782e3004611f438b80a510b200ac00a87cb00d20d141a88355112200e2015c0a5013a3c240068031006606b42d782e30e2e027442c80c1094602843a587470e82131c284803b1d7e008c7908f131e3a00ac503403b8dce215c33b825b080500ce01884c50046029400a90070001003604e80a5001a0002018c1ad0b5e458c05840238162029403f807b0001007e23e80ea800711340014013822a0cf2004c0470022026c0288009008e004402480a30052004c00f847d12d206c42a380e7007e224401991b900623e8c01d835b00464b1c78c40238a8e146c2d580bb004500ee2a381b108fa1c7c24290ff212e163a018c547036211f40248395036a05a424380308067147c28690fe803f3c6c0288f21003e3c04023801101463c24009800923723c642a08181051e4a3401d8f048027007c0288009008e00440518029002612840198f211e123c047758edf1e3600fc4e78f051152236c93040338026011c0088009237200a403f847d0b4a016429d80eb0cf62aec71c85e0806325a41ad401f8066011a004c0470022026c023801101460144004801500823b7c79091b900623c4c21e801f11ae00440518f09051e010c78240318062011c00891b901460144004801500820124014847921ea489c14784851e0a01142a092c701ae026408491ce808b011c00891b91e42028c7848edf1dd6021444988db0087498406c4031808e00448dc80d90876011c00891b900a23c840518f0900823b7c0048015005200c422a8f13003e235c9308042803f011c00891b9023a00a42478049111e24940428eeb0a824b1c2c88503096612d478d81b101ce473c1ef801e806310ec76f8031091e3c742e9824b0846247c463828f281e3c12020c04700220114008804900fe00dc0298029091e028c00a80090136129424e8e3b1e123c848dc8f7100b23c6c14f92d91e020a3c7829261040a00d446b8f23118a24748778f1d0082173c03c8479004d014602e804780a2011c00082a31d11017e73a8e6480bb0114008405980fe034202bc04900fe014c23c8e7521ea04c40358601002d0146023809f1d1100368a08f18800b00140064015800a0052027c005034d011e0028e90805300440148045801e46e2017c0110146024477b4029805200bc021cf05007f004414791b8805300bc00880a31e1200bc0148f010067004414f91b8805300cc008802f23723c8415780a301223bdc93088d511c200fc78d9141005100fe017820524c2235c46290ef1e3a23644538011237238ec05180911dee38e401a8f230f821b9ca02803f1dd6273c0c68ede807f00445a291b880773c8c01ac6cf019500ce0178f18805300a40328f22805f026c008401f88fa01fc29d804b22c6163c2d386bb003e1fca014cf0907e23c8a008c0051ec600140084027a5aa108a009c0051d7e004c7ae402588da19ec33e868f241900160028f1f0532022401440058546001401390a1051a412c012812d110100960128ec5000a42841468ef32095009614680a72032009484c8199209600148509051004d0096012908b051a412c013896920ea0a5c7f99062804f009c09482a101120a54014c0b5012202ca013d03300430a8c780401f8a8a1e64025401b81823dc200cc18508fa06b429d8b3515be2b247b98e41069201fc23e853b024a2c8a00acf5d020600340588f1901363afc78c800120ba))) (q (ReplayFast.packedGroup 4 0x164c00f401d8016003c373803b001a006c9c7802500a21934300805d230607d400e40039e3a03d400780031e41002e0058026802b00847918f1b1e423c1401a8f008017003400582a30055002e00787cd0052009c006800b03122f7418192090b6a03b4933853f10a600543fc40278546009c77b4029881a0a8c77b840d004f0a8c0174023801a00b2004c0091ded00660958046802f003400c40038006008200ac04101f500460088ede8027008c0314011802600440138f128023000415180110092005c00080530029005e0088065094200a401380488023017c0188f1f030a00ec00b8013002200cc02885b325d6044c250860122be0c3c02e40379dca13449238489008900ce0068107006500560078015002e004c0088029006e1154252849d01ee015a019c0311c7200c40078015030a005c0098011280e3c8a00bc0650042009c00b81c3005f0024016c05b0091005e01e8017048a00bc0168b1f202e093c023402f804e00bc01e8017008e093c124845f006500f601380131e25005e01380171dee00b601384a10002003c03381851e9a00aa00bc02d004e00bc013845f1e3e009c0078049001a005c01e8f008067405c818800d000200f40078016805b009c108802d008621e422f8f1d004e000400785d31af63c8434a86cd1af9) (q (ReplayFast.packedGroup 2 0x8c00340038016000c00786e7271e004c14f828f0029001e78980070021003600580030dce3c8c008800f1e4200e401d8059002e00b400685b303ee012c0fe801b1e36001401b87d3023e12540278c7d0a96013200bc0030016016401d86e71e4600440078f211c7600b4006801b1e361f4c00e8005002e) (ReplayFast.packedGroup 0 0x6500020a8c00180190011000e0068003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42714 : (runProg 6 (evenMask 217) (s42714,get4 s42714 0) p42714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h86 h94 h98 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s42714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,(R (R Z7403 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u72 Z823 72),Z4136,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u94 Z1636 94),Z4718,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2623,Z5778,Z2623,Z2623⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3384,(R (R Z7784 u46 46) u54 54),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z4272,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨Z2064,Z5033,Z2064,Z2064⟩,⟨(R u101 Z2738 101),(R Z6677 u54 54),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3591,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u72 Z1244 72),Z4460,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2243,Z5184,Z2243,Z2243⟩,⟨(R u57 Z2918 57),(R (R (R Z6951 u6 6) u40 40) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u94 Z707 94),Z3841,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1428 91),Z4590,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,Z5380,Z2427,Z2427⟩,⟨Z3099,Z7188,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3283,(R Z7471 u54 54),(R u65 Z31 65)⟩,⟨(R u86 Z922 86),Z4168,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u38 (R u34 Z1729 34) 38),Z4914,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2653,Z5852,Z2653,Z2653⟩⟩,⟨⟨(R u72 Z384 72),Z3441,(R (R (R Z7815 u40 40) u54 54) u104 104),(R u72 Z384 72)⟩,⟨(R u86 Z1140 86),Z4304,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2156,Z5067,Z2156,Z2156⟩,⟨Z2813,Z6760,Z2813,Z2813⟩⟩,⟨⟨Z583,Z3642,Z583,Z583⟩,⟨(R Z1332 u30 30),Z4492,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2263,Z5241,Z2263,Z2263⟩,⟨(R u121 Z2942 121),(R (R (R Z7014 u6 6) u40 40) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z740,Z3879,Z740,Z740⟩,⟨(R u94 (R u86 Z1531 86) 94),Z4622,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R Z2460 u40 40),Z5548,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3158,(R Z7221 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3304,(R Z7572 u46 46),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),Z4204,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u34 Z1822 34),Z4935,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2671,Z6167,Z2671,Z2671⟩⟩,⟨⟨Z429,Z3488,Z429,Z429⟩,⟨Z1183,Z4394,Z1183,Z1183⟩,⟨Z2197,Z5115,Z2197,Z2197⟩,⟨Z2854,(R (R Z6858 u40 40) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z607,Z3729,Z607,Z607⟩,⟨(R u91 Z1379 91),Z4526,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z5274,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),(R (R Z7060 u40 40) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,Z4068,Z776,Z776⟩,⟨Z1553,Z4654,Z1553,Z1553⟩,⟨Z2488,Z5666,Z2488,Z2488⟩,⟨Z3198,(R (R Z7270 u40 40) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3323,(R (R Z7663 u40 40) u104 104),(R Z163 u8 8)⟩,⟨Z1025,Z4236,Z1025,Z1025⟩,⟨(R u101 Z1894 101),Z4995,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2688,(R Z6472 u46 46),Z2688,Z2688⟩⟩,⟨⟨Z495,Z3545,Z495,Z495⟩,⟨(R (R Z1225 u8 8) u22 22),Z4428,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2227,Z5156,Z2227,Z2227⟩,⟨Z2890,(R Z6910 u6 6),Z2890,Z2890⟩⟩,⟨⟨Z665,Z3789,Z665,Z665⟩,⟨(R u27 Z1396 27),Z4558,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z5340,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7148 u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u72 Z805 72),Z4100,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1591 91),Z4686,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2582,Z5708,Z2582,Z2582⟩,⟨Z3239,(R (R Z7312 u40 40) u104 104),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3271,(R (R Z7426 u40 40) u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z866 65),Z4144,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1646 94),Z4726,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2639,Z5788,Z2639,Z2639⟩⟩,⟨⟨Z300,Z3403,(R (R Z7799 u40 40) u104 104),Z300⟩,⟨(R u94 (R u86 Z1123 86) 94),Z4280,(R u94 (R u86 Z1123 86) 94),(R u94 (R u86 Z1123 86) 94)⟩,⟨(R u121 Z2102 121),Z5039,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2746 101),(R (R (R Z6723 u6 6) u40 40) u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3613,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,Z4468,Z1254,Z1254⟩,⟨Z2251,Z5196,Z2251,Z2251⟩,⟨(R u57 Z2926 57),(R (R (R Z6974 u6 6) u40 40) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u94 Z713 94),Z3860,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1447,Z4598,Z1447,Z1447⟩,⟨Z2431,Z5400,Z2431,Z2431⟩,⟨Z3103,Z7197,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3292,Z7537,(R u1 Z37 1)⟩,⟨Z936,Z4176,Z936,Z936⟩,⟨Z1785,Z4919,Z1785,Z1785⟩,⟨Z2657,Z5963,Z2657,Z2657⟩⟩,⟨⟨(R u72 Z391 72),Z3447,(R Z7822 u46 46),(R u72 Z391 72)⟩,⟨Z1149,Z4312,Z1149,Z1149⟩,⟨(R Z2165 u98 98),Z5075,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6797,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z589,Z3649,Z589,Z589⟩,⟨(R u94 Z1352 94),Z4500,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2267,Z5248,Z2267,Z2267⟩,⟨(R u57 Z2947 57),(R (R Z7022 u6 6) u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z757,Z3883,Z757,Z757⟩,⟨(R u94 Z1536 94),Z4630,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2465,Z5589,Z2465,Z2465⟩,⟨(R (R (R Z3182 u30 30) u46 46) u54 54),(R Z7232 u46 46),(R (R (R Z3182 u30 30) u46 46) u54 54),(R (R (R Z3182 u30 30) u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3309,(R (R Z7607 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1001,Z4212,Z1001,Z1001⟩,⟨(R u34 Z1832 34),Z4946,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2676,(R Z6211 u46 46),Z2676,Z2676⟩⟩,⟨⟨Z455,Z3508,Z455,Z455⟩,⟨Z1195,Z4402,Z1195,Z1195⟩,⟨Z2205,Z5121,Z2205,Z2205⟩,⟨Z2858,(R (R Z6862 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,⟨(R u91 Z1383 91),Z4534,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z5285,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),Z7067,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z781,Z4076,Z781,Z781⟩,⟨(R u27 Z1560 27),Z4662,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),Z5675,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u94 Z3202 94),Z7276,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3333,(R Z7667 u46 46),(R u72 Z172 72)⟩,⟨Z1034,Z4244,Z1034,Z1034⟩,⟨(R u101 Z1898 101),Z5000,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2692,(R (R Z6612 u40 40) u104 104),Z2692,Z2692⟩⟩,⟨⟨Z501,Z3564,Z501,Z501⟩,⟨(R u86 Z1231 86),Z4436,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨Z2231,Z5163,Z2231,Z2231⟩,⟨Z2900,(R Z6920 u6 6),Z2900,Z2900⟩⟩,⟨⟨Z670,Z3799,Z670,Z670⟩,⟨(R u27 Z1400 27),Z4566,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z5347,Z2401,Z2401⟩,⟨Z3074,Z7153,Z3074,Z3074⟩⟩,⟨⟨Z810,Z4108,Z810,Z810⟩,⟨(R u91 Z1598 91),Z4694,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u98 98),Z5737,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3246,Z7331,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3275,(R (R Z7461 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z883,Z4152,Z883,Z883⟩,⟨Z1652,Z4904,Z1652,Z1652⟩,⟨Z2645,Z5817,Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3417,(R (R (R Z7804 u40 40) u46 46) u104 104),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u86 Z1131 86),Z4288,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u34 Z2119 34),Z5054,(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨(R u86 Z2783 86),(R (R Z6740 u40 40) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u91 Z558 91),Z3617,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4476,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2255,Z5222,Z2255,Z2255⟩,⟨(R u121 Z2931 121),(R Z6981 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z719,Z3864,Z719,Z719⟩,⟨(R Z1469 u30 30),Z4606,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,Z5523,Z2435,Z2435⟩,⟨(R u57 Z3118 57),(R (R Z7207 u40 40) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3296,(R (R Z7542 u40 40) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u27 Z954 27),Z4184,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z4925,Z1799,Z1799⟩,⟨Z2661,(R (R Z6000 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3456,(R (R Z7834 u46 46) u54 54),(R (R u72 Z401 72) u104 104)⟩,⟨Z1154,Z4376,Z1154,Z1154⟩,⟨(R Z2169 u98 98),Z5085,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2837,(R (R Z6810 u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨Z596,Z3715,Z596,Z596⟩,⟨(R u27 Z1368 27),Z4508,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2271,Z5253,Z2271,Z2271⟩,⟨(R u57 Z2951 57),(R (R Z7028 u6 6) u54 54),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z765,Z3891,Z765,Z765⟩,⟨(R u94 (R u86 Z1540 86) 94),Z4638,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2473,Z5593,Z2473,Z2473⟩,⟨Z3187,(R (R Z7257 u40 40) u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3313,(R Z7622 u46 46),(R u65 Z125 65)⟩,⟨Z1011,Z4220,Z1011,Z1011⟩,⟨Z1852,Z4983,Z1852,Z1852⟩,⟨Z2680,Z6301,Z2680,Z2680⟩⟩,⟨⟨Z469,Z3515,Z469,Z469⟩,⟨Z1199,Z4410,Z1199,Z1199⟩,⟨Z2219,Z5128,Z2219,Z2219⟩,⟨Z2877,Z6874,Z2877,Z2877⟩⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,⟨(R u91 Z1388 91),Z4542,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z5294,Z2368,Z2368⟩,⟨Z2998,(R (R Z7087 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z789,Z4084,Z789,Z789⟩,⟨(R u27 Z1570 27),Z4670,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u34 Z2544 34),Z5688,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3211,(R Z7281 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z181,Z3341,(R (R Z7771 u40 40) u104 104),Z181⟩,⟨Z1038,Z4252,Z1038,Z1038⟩,⟨(R u101 Z1903 101),Z5018,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2696,(R (R (R Z6620 u40 40) u54 54) u104 104),Z2696,Z2696⟩⟩,⟨⟨Z507,Z3570,Z507,Z507⟩,⟨(R u72 Z1235 72),Z4444,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2235,Z5170,Z2235,Z2235⟩,⟨(R Z2908 u104 104),(R Z6928 u6 6),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z3826,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u27 Z1404 27),Z4574,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2411,Z5358,Z2411,Z2411⟩,⟨Z3089,Z7169,Z3089,Z3089⟩⟩,⟨⟨Z815,Z4116,Z815,Z815⟩,⟨Z1626,Z4702,Z1626,Z1626⟩,⟨Z2594,Z5757,Z2594,Z2594⟩,⟨Z3258,(R (R Z7362 u40 40) u104 104),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3279,(R (R (R Z7465 u40 40) u54 54) u104 104),(R u65 Z27 65)⟩,⟨(R Z908 u22 22),Z4160,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4909,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2649,Z5841,Z2649,Z2649⟩⟩,⟨⟨Z352,Z3434,(R (R (R Z7809 u40 40) u54 54) u104 104),Z352⟩,⟨(R u94 (R u86 Z1136 86) 94),Z4296,(R u94 (R u86 Z1136 86) 94),(R u94 (R u86 Z1136 86) 94)⟩,⟨(R Z2140 u46 46),Z5063,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u86 Z2797 86),Z6755,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,⟨(R Z1328 u30 30),Z4484,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2259,Z5237,Z2259,Z2259⟩,⟨(R u121 Z2935 121),(R (R (R (R Z7010 u6 6) u40 40) u46 46) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z733,Z3874,Z733,Z733⟩,⟨Z1499,Z4614,Z1499,Z1499⟩,⟨Z2454,Z5529,Z2454,Z2454⟩,⟨(R u121 Z3142 121),Z7211,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3300,Z7550,(R u65 Z64 65)⟩,⟨(R u91 Z970 91),Z4192,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,Z4930,Z1817,Z1817⟩,⟨Z2665,(R (R (R Z6070 u6 6) u40 40) u104 104),Z2665,Z2665⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3465,(R Z7839 u46 46),(R (R u72 Z405 72) u104 104)⟩,⟨Z1164,Z4384,Z1164,Z1164⟩,⟨Z2191,Z5107,Z2191,Z2191⟩,⟨Z2845,Z6851,Z2845,Z2845⟩⟩,⟨⟨Z603,Z3721,Z603,Z603⟩,⟨(R u27 Z1374 27),Z4518,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2275,Z5259,Z2275,Z2275⟩,⟨(R u57 Z2955 57),Z7038,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,Z4056,Z772,Z772⟩,⟨(R u94 (R u86 Z1544 86) 94),Z4646,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2483 u104 104),Z5636,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u94 Z3194 94),Z7263,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,Z7656,(R u65 Z130 65)⟩,⟨Z1018,Z4228,Z1018,Z1018⟩,⟨(R (R Z1865 u98 98) u104 104),Z4989,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2684,(R (R Z6370 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨Z475,Z3522,Z475,Z475⟩,⟨Z1208,Z4420,Z1208,Z1208⟩,⟨Z2223,Z5132,Z2223,Z2223⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6901 u6 6),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z624,Z3780,Z624,Z624⟩,⟨(R u91 Z1392 91),Z4550,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2377 u102 102),Z5300,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7141,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4092,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z4678,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2571,Z5696,Z2571,Z2571⟩,⟨Z3232,Z7295,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z187,Z3355,(R Z7776 u46 46),Z187⟩,⟨Z1042,Z4264,Z1042,Z1042⟩,⟨(R u101 Z1997 101),Z5026,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2729 101),Z6637,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z511,Z3577,Z511,Z511⟩,⟨(R u86 Z1240 86),Z4452,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2239,Z5176,Z2239,Z2239⟩,⟨(R u57 Z2914 57),(R Z6939 u6 6),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z702,Z3832,Z702,Z702⟩,⟨(R u91 Z1424 91),Z4582,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z5375,Z2418,Z2418⟩,⟨Z3095,(R Z7182 u46 46),Z3095,Z3095⟩⟩,⟨⟨Z819,Z4124,Z819,Z819⟩,⟨(R Z1630 u30 30),Z4710,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2616,Z5767,Z2616,Z2616⟩,⟨Z3263,(R (R (R Z7374 u40 40) u54 54) u104 104),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3268,(R (R Z7415 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z826,Z4138,Z826,Z826⟩,⟨Z1642,Z4720,Z1642,Z1642⟩,⟨Z2626,Z5782,Z2626,Z2626⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3385,Z7787,(R u101 (R u65 Z239 65) 101)⟩,⟨(R u86 Z1069 86),Z4274,(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨(R u57 Z2067 57),Z5034,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2740 101),(R Z6678 u54 54),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3593,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1245,Z4462,Z1245,Z1245⟩,⟨Z2245,Z5185,Z2245,Z2245⟩,⟨(R u57 Z2923 57),(R (R Z6953 u6 6) u46 46),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u94 Z709 94),Z3854,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1429 91),Z4592,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2428,Z5381,Z2428,Z2428⟩,⟨Z3100,Z7190,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3284,(R Z7474 u46 46),(R u65 Z32 65)⟩,⟨Z924,Z4170,Z924,Z924⟩,⟨(R u34 (R Z1736 u33 33) 34),Z4915,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2654,Z5860,Z2654,Z2654⟩⟩,⟨⟨(R u72 Z385 72),Z3443,(R (R (R Z7816 u40 40) u54 54) u104 104),(R u72 Z385 72)⟩,⟨(R u94 (R u86 Z1141 86) 94),Z4306,(R u94 (R u86 Z1141 86) 94),(R u94 (R u86 Z1141 86) 94)⟩,⟨Z2159,Z5068,Z2159,Z2159⟩,⟨Z2815,Z6764,Z2815,Z2815⟩⟩,⟨⟨Z586,Z3644,Z586,Z586⟩,⟨(R u94 Z1345 94),Z4494,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2264,Z5242,Z2264,Z2264⟩,⟨(R u121 Z2944 121),(R (R (R Z7015 u6 6) u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z745,Z3880,Z745,Z745⟩,⟨(R u94 Z1533 94),Z4624,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2461 u40 40) u46 46),Z5550,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨(R (R Z3179 u46 46) u54 54),Z7223,(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3306,(R Z7599 u46 46),(R u1 Z91 1)⟩,⟨Z985,Z4206,Z985,Z985⟩,⟨Z1826,Z4940,Z1826,Z1826⟩,⟨Z2673,Z6187,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z3489,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1190,Z4396,Z1190,Z1190⟩,⟨Z2198,Z5118,Z2198,Z2198⟩,⟨Z2855,(R (R Z6859 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z609,Z3750,Z609,Z609⟩,⟨(R u91 Z1380 91),Z4528,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z5275,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),Z7061,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,Z4070,Z777,Z777⟩,⟨(R u27 Z1554 27),Z4656,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z5667,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u94 Z3199 94),(R (R Z7271 u40 40) u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3325,(R (R (R Z7664 u40 40) u54 54) u104 104),(R Z164 u8 8)⟩,⟨Z1029,Z4238,Z1029,Z1029⟩,⟨(R u101 Z1895 101),Z4996,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2689,(R (R Z6570 u40 40) u104 104),Z2689,Z2689⟩⟩,⟨⟨Z497,Z3546,Z497,Z497⟩,⟨(R (R Z1227 u8 8) u22 22),Z4430,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2228,Z5157,Z2228,Z2228⟩,⟨Z2892,(R (R Z6911 u6 6) u46 46),Z2892,Z2892⟩⟩,⟨⟨Z666,Z3792,Z666,Z666⟩,⟨(R u27 Z1397 27),Z4560,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z5341,Z2388,Z2388⟩,⟨Z3052,(R (R (R Z7149 u40 40) u54 54) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z807,Z4102,Z807,Z807⟩,⟨(R u91 Z1592 91),Z4688,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z5716,Z2585,Z2585⟩,⟨Z3240,(R (R Z7324 u40 40) u104 104),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3272,Z7433,(R u65 Z20 65)⟩,⟨(R u65 Z868 65),Z4146,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u94 Z1647 94),Z4728,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2641,Z5789,Z2641,Z2641⟩⟩,⟨⟨Z317,Z3412,(R (R (R Z7800 u40 40) u54 54) u104 104),Z317⟩,⟨(R u86 Z1125 86),Z4282,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2106 121),Z5040,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2748,(R (R Z6725 u6 6) u46 46),Z2748,Z2748⟩⟩,⟨⟨(R u91 Z548 91),Z3614,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4470,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2252,Z5198,Z2252,Z2252⟩,⟨(R u57 Z2928 57),(R (R Z6976 u6 6) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z715,Z3861,Z715,Z715⟩,⟨Z1461,Z4600,Z1461,Z1461⟩,⟨Z2432,Z5404,Z2432,Z2432⟩,⟨Z3105,Z7198,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3293,(R (R Z7539 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z4178,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1786 u33 33) u39 39),Z4921,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2658,Z5974,Z2658,Z2658⟩⟩,⟨⟨(R u72 Z393 72),Z3451,(R Z7824 u54 54),(R u72 Z393 72)⟩,⟨Z1150,Z4370,Z1150,Z1150⟩,⟨Z2166,Z5076,Z2166,Z2166⟩,⟨Z2833,(R (R Z6798 u40 40) u104 104),Z2833,Z2833⟩⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,⟨Z1357,Z4502,Z1357,Z1357⟩,⟨Z2268,Z5249,Z2268,Z2268⟩,⟨(R u57 Z2948 57),(R (R Z7023 u6 6) u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,Z3884,Z758,Z758⟩,⟨(R u94 (R u86 Z1537 86) 94),Z4632,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2467,Z5590,Z2467,Z2467⟩,⟨(R (R (R Z3183 u30 30) u46 46) u54 54),(R Z7235 u54 54),(R (R (R Z3183 u30 30) u46 46) u54 54),(R (R (R Z3183 u30 30) u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3310,(R (R (R Z7609 u40 40) u54 54) u104 104),(R u65 Z116 65)⟩,⟨Z1002,Z4214,Z1002,Z1002⟩,⟨(R u34 Z1833 34),Z4967,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2677,Z6219,Z2677,Z2677⟩⟩,⟨⟨Z459,Z3509,Z459,Z459⟩,⟨Z1196,Z4404,Z1196,Z1196⟩,⟨Z2207,Z5122,Z2207,Z2207⟩,⟨Z2859,(R Z6863 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z613,Z3758,Z613,Z613⟩,⟨(R u91 Z1384 91),Z4536,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,Z5290,Z2356,Z2356⟩,⟨(R u121 Z2980 121),(R (R Z7074 u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z783,Z4078,Z783,Z783⟩,⟨(R u27 Z1564 27),Z4664,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z5680,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u94 Z3203 94),(R Z7278 u46 46),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z175,Z3335,Z7683,Z175⟩,⟨Z1035,Z4246,Z1035,Z1035⟩,⟨(R u101 Z1899 101),Z5012,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2693,(R (R Z6614 u40 40) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z504,Z3566,Z504,Z504⟩,⟨Z1232,Z4438,Z1232,Z1232⟩,⟨Z2232,Z5165,Z2232,Z2232⟩,⟨Z2903,(R (R (R Z6924 u6 6) u40 40) u104 104),Z2903,Z2903⟩⟩,⟨⟨Z671,Z3823,Z671,Z671⟩,⟨(R u27 Z1401 27),Z4568,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5355,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3075,(R Z7155 u54 54),Z3075,Z3075⟩⟩,⟨⟨(R u72 Z811 72),Z4110,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1606,Z4696,Z1606,Z1606⟩,⟨(R Z2591 u98 98),Z5750,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3247,(R (R Z7335 u40 40) u104 104),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3276,(R (R (R Z7462 u40 40) u46 46) u104 104),(R u65 Z24 65)⟩,⟨Z898,Z4154,Z898,Z898⟩,⟨Z1657,Z4905,Z1657,Z1657⟩,⟨Z2646,Z5820,Z2646,Z2646⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3418,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨(R u94 (R u86 Z1132 86) 94),Z4290,(R u94 (R u86 Z1132 86) 94),(R u94 (R u86 Z1132 86) 94)⟩,⟨(R u34 Z2131 34),Z5059,(R u34 Z2131 34),(R u34 Z2131 34)⟩,⟨Z2790,Z6744,Z2790,Z2790⟩⟩,⟨⟨Z560,Z3618,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4478,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2256,Z5227,Z2256,Z2256⟩,⟨(R u121 Z2932 121),(R (R (R Z7001 u6 6) u40 40) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z724,Z3866,Z724,Z724⟩,⟨(R Z1470 u30 30),Z4608,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,Z5525,Z2441,Z2441⟩,⟨(R u121 Z3132 121),Z7208,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3297,(R (R (R Z7543 u40 40) u54 54) u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z956 27),Z4186,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1812,Z4927,Z1812,Z1812⟩,⟨Z2662,(R Z6034 u6 6),Z2662,Z2662⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3460,(R Z7835 u46 46),(R (R u72 Z402 72) u104 104)⟩,⟨Z1155,Z4378,Z1155,Z1155⟩,⟨Z2170,Z5102,Z2170,Z2170⟩,⟨Z2839,(R (R Z6821 u40 40) u104 104),Z2839,Z2839⟩⟩,⟨⟨Z598,Z3716,Z598,Z598⟩,⟨(R u27 Z1369 27),Z4512,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2272,Z5255,Z2272,Z2272⟩,⟨(R u57 Z2952 57),(R (R Z7031 u6 6) u54 54),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4640,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2474,Z5595,Z2474,Z2474⟩,⟨(R u94 Z3188 94),Z7258,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3314,Z7629,(R u65 Z126 65)⟩,⟨Z1013,Z4222,Z1013,Z1013⟩,⟨Z1853,Z4984,Z1853,Z1853⟩,⟨Z2681,(R (R Z6318 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z471,Z3517,Z471,Z471⟩,⟨Z1200,Z4412,Z1200,Z1200⟩,⟨Z2220,Z5129,Z2220,Z2220⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6889 u6 6),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z617,Z3764,Z617,Z617⟩,⟨(R u91 Z1389 91),Z4544,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z5295,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7099 u40 40) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z790,Z4086,Z790,Z790⟩,⟨(R u27 Z1571 27),Z4672,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u34 Z2557 34),Z5690,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3219,Z7283,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3351,(R (R Z7772 u40 40) u104 104),(R u72 Z184 72)⟩,⟨Z1039,Z4258,Z1039,Z1039⟩,⟨(R (R u101 Z1904 101) u102 102),Z5020,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2697,(R (R Z6621 u40 40) u104 104),Z2697,Z2697⟩⟩,⟨⟨Z508,Z3572,Z508,Z508⟩,⟨Z1236,Z4446,Z1236,Z1236⟩,⟨Z2236,Z5172,Z2236,Z2236⟩,⟨(R Z2909 u104 104),(R Z6934 u6 6),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R (R Z695 u6 6) u30 30) u46 46),Z3828,(R (R (R Z695 u6 6) u30 30) u46 46),(R (R (R Z695 u6 6) u30 30) u46 46)⟩,⟨(R u91 Z1421 91),Z4576,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z5361,Z2414,Z2414⟩,⟨Z3090,Z7173,Z3090,Z3090⟩⟩,⟨⟨Z816,Z4118,Z816,Z816⟩,⟨(R Z1627 u30 30),Z4704,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2598,Z5760,Z2598,Z2598⟩,⟨Z3259,Z7366,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3280,(R (R Z7466 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u86 Z910 86),Z4162,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z4911,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2650,Z5844,Z2650,Z2650⟩⟩,⟨⟨(R u72 Z380 72),Z3436,(R (R Z7810 u40 40) u104 104),(R u72 Z380 72)⟩,⟨(R u86 Z1137 86),Z4298,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2144,Z5064,Z2144,Z2144⟩,⟨(R Z2800 u102 102),Z6757,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z576,Z3633,Z576,Z576⟩,⟨(R Z1329 u30 30),Z4486,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2260,Z5238,Z2260,Z2260⟩,⟨(R u121 Z2937 121),(R (R (R Z7011 u6 6) u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z735,Z3875,Z735,Z735⟩,⟨(R u94 Z1527 94),Z4616,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2456 u40 40) u46 46),Z5542,(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨(R u121 Z3143 121),(R Z7212 u54 54),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3301,(R Z7553 u46 46),(R u65 Z66 65)⟩,⟨(R u91 Z971 91),Z4198,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,Z4931,Z1818,Z1818⟩,⟨Z2666,(R (R (R Z6072 u6 6) u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z406,Z3469,(R Z7849 u54 54),Z406⟩,⟨Z1167,Z4386,Z1167,Z1167⟩,⟨Z2193,Z5108,Z2193,Z2193⟩,⟨Z2847,Z6852,Z2847,Z2847⟩⟩,⟨⟨Z604,Z3722,Z604,Z604⟩,⟨(R u27 Z1376 27),Z4520,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u101 Z2304 101),Z5261,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),(R Z7047 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z773,Z4058,Z773,Z773⟩,⟨(R u94 Z1545 94),Z4648,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2485 u104 104),Z5644,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3195,(R (R Z7265 u40 40) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z141,Z3319,(R (R Z7660 u40 40) u104 104),Z141⟩,⟨Z1019,Z4230,Z1019,Z1019⟩,⟨(R (R Z1866 u98 98) u104 104),Z4992,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2685,(R (R Z6418 u40 40) u104 104),Z2685,Z2685⟩⟩,⟨⟨Z478,Z3524,Z478,Z478⟩,⟨Z1210,Z4422,Z1210,Z1210⟩,⟨Z2224,Z5133,Z2224,Z2224⟩,⟨Z2886,(R Z6902 u6 6),Z2886,Z2886⟩⟩,⟨⟨Z630,Z3784,Z630,Z630⟩,⟨(R u91 Z1393 91),Z4552,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2379 u102 102),Z5304,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7145 u40 40) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4094,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z4680,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z5699,Z2574,Z2574⟩,⟨Z3233,(R (R Z7299 u40 40) u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z191,Z3357,Z7778,Z191⟩,⟨Z1053,Z4266,Z1053,Z1053⟩,⟨(R u101 Z1998 101),Z5027,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2732 101),(R Z6657 u46 46),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z512,Z3578,Z512,Z512⟩,⟨(R u86 (R u72 Z1241 72) 86),Z4454,(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨Z2240,Z5178,Z2240,Z2240⟩,⟨(R u57 Z2915 57),(R (R Z6940 u6 6) u46 46),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u94 Z703 94),Z3833,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1425 91),Z4584,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,Z5376,Z2420,Z2420⟩,⟨Z3096,Z7184,Z3096,Z3096⟩⟩,⟨⟨(R u72 Z820 72),Z4126,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1631,Z4712,Z1631,Z1631⟩,⟨Z2618,Z5771,Z2618,Z2618⟩,⟨Z3264,(R Z7377 u46 46),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3269,Z7421,(R u1 Z9 1)⟩,⟨(R u1 Z836 1),Z4140,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u94 Z1644 94),Z4722,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2627,Z5785,Z2627,Z2627⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3386,(R (R (R Z7797 u40 40) u46 46) u104 104),(R u86 (R u72 Z285 72) 86)⟩,⟨(R u86 Z1070 86),Z4276,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨(R u121 Z2093 121),Z5036,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2742 101),(R Z6714 u6 6),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3594,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1246 72),Z4464,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2249,Z5190,Z2249,Z2249⟩,⟨(R u57 Z2924 57),(R (R (R Z6963 u6 6) u40 40) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z710,Z3858,Z710,Z710⟩,⟨(R u91 Z1430 91),Z4594,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,Z5390,Z2429,Z2429⟩,⟨Z3101,(R (R Z7194 u40 40) u104 104),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3288,(R Z7483 u54 54),(R u65 Z33 65)⟩,⟨(R u86 Z927 86),Z4172,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1765,Z4916,Z1765,Z1765⟩,⟨Z2655,Z5872,Z2655,Z2655⟩⟩,⟨⟨(R u72 Z387 72),Z3445,(R Z7819 u46 46),(R u72 Z387 72)⟩,⟨(R u86 Z1144 86),Z4308,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2162,Z5071,Z2162,Z2162⟩,⟨Z2824,Z6775,Z2824,Z2824⟩⟩,⟨⟨Z587,Z3645,Z587,Z587⟩,⟨(R u94 Z1350 94),Z4496,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2265,Z5244,Z2265,Z2265⟩,⟨(R u121 Z2945 121),(R (R Z7016 u6 6) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z747,Z3881,Z747,Z747⟩,⟨(R u94 (R u86 Z1534 86) 94),Z4626,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2462,Z5567,Z2462,Z2462⟩,⟨(R (R Z3180 u30 30) u54 54),Z7226,(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3307,(R (R Z7605 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z989,Z4208,Z989,Z989⟩,⟨Z1827,Z4942,Z1827,Z1827⟩,⟨Z2674,(R (R Z6202 u40 40) u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z437 65),Z3491,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1193,Z4398,Z1193,Z1193⟩,⟨Z2201,Z5119,Z2201,Z2201⟩,⟨Z2856,(R (R (R Z6860 u40 40) u54 54) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z610,Z3752,Z610,Z610⟩,⟨(R u91 Z1381 91),Z4530,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z5276,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R Z7062 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,⟨(R u27 Z1558 27),Z4658,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z5671,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u94 Z3200 94),(R Z7272 u46 46),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3326,(R (R Z7665 u40 40) u104 104),(R Z166 u8 8)⟩,⟨Z1031,Z4240,Z1031,Z1031⟩,⟨(R u101 Z1896 101),Z4997,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2690,(R (R Z6572 u40 40) u104 104),Z2690,Z2690⟩⟩,⟨⟨Z498,Z3547,Z498,Z498⟩,⟨(R u86 Z1228 86),Z4432,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2229,Z5158,Z2229,Z2229⟩,⟨Z2894,(R Z6912 u6 6),Z2894,Z2894⟩⟩,⟨⟨Z668,Z3793,Z668,Z668⟩,⟨(R u27 Z1398 27),Z4562,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z5342,Z2389,Z2389⟩,⟨Z3069,(R (R Z7151 u40 40) u104 104),Z3069,Z3069⟩⟩,⟨⟨(R u72 Z808 72),Z4104,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1596 91),Z4690,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2588 u98 98),Z5735,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3241,(R Z7326 u46 46),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3273,(R (R Z7453 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z875 65),Z4148,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u94 Z1648 94),Z4730,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2642,Z5793,Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3413,(R (R Z7801 u40 40) u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u94 (R u86 Z1129 86) 94),Z4284,(R u94 (R u86 Z1129 86) 94),(R u94 (R u86 Z1129 86) 94)⟩,⟨Z2112,Z5041,Z2112,Z2112⟩,⟨Z2780,(R Z6727 u6 6),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z554 91),Z3615,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4472,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2253,Z5201,Z2253,Z2253⟩,⟨(R u57 Z2929 57),(R Z6977 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u94 Z716 94),Z3862,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1467,Z4602,Z1467,Z1467⟩,⟨Z2433,Z5509,Z2433,Z2433⟩,⟨(R u57 Z3106 57),(R Z7199 u54 54),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3294,(R (R (R Z7540 u40 40) u46 46) u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u27 Z945 27),Z4180,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1787 u33 33) u39 39),Z4923,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2659,Z5993,Z2659,Z2659⟩⟩,⟨⟨(R u72 Z396 72),Z3452,(R Z7827 u54 54),(R u72 Z396 72)⟩,⟨Z1151,Z4372,Z1151,Z1151⟩,⟨(R Z2167 u98 98),Z5081,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2834,Z6799,Z2834,Z2834⟩⟩,⟨⟨Z591,Z3708,Z591,Z591⟩,⟨(R u27 Z1363 27),Z4504,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2269,Z5251,Z2269,Z2269⟩,⟨(R u57 Z2949 57),(R (R (R Z7024 u6 6) u46 46) u54 54),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z759,Z3885,Z759,Z759⟩,⟨(R u94 Z1538 94),Z4634,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2468,Z5591,Z2468,Z2468⟩,⟨(R (R (R Z3184 u30 30) u46 46) u54 54),Z7236,(R (R (R Z3184 u30 30) u46 46) u54 54),(R (R (R Z3184 u30 30) u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3311,(R (R Z7610 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1005,Z4216,Z1005,Z1005⟩,⟨(R u34 Z1834 34),Z4977,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2678,(R (R Z6262 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z460,Z3510,Z460,Z460⟩,⟨Z1197,Z4406,Z1197,Z1197⟩,⟨Z2209,Z5124,Z2209,Z2209⟩,⟨Z2866,(R Z6870 u46 46),Z2866,Z2866⟩⟩,⟨⟨Z614,Z3760,Z614,Z614⟩,⟨(R u91 Z1385 91),Z4538,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2359,Z5292,Z2359,Z2359⟩,⟨(R u121 Z2981 121),Z7075,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z784,Z4080,Z784,Z784⟩,⟨(R u27 Z1565 27),Z4666,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z5682,Z2537,Z2537⟩,⟨(R u94 Z3204 94),(R Z7279 u46 46),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3337,(R (R Z7769 u40 40) u104 104),(R u72 Z178 72)⟩,⟨Z1036,Z4248,Z1036,Z1036⟩,⟨(R u101 Z1901 101),Z5013,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2694,(R (R Z6616 u40 40) u104 104),Z2694,Z2694⟩⟩,⟨⟨Z505,Z3568,Z505,Z505⟩,⟨(R u72 Z1233 72),Z4440,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2233,Z5167,Z2233,Z2233⟩,⟨(R Z2906 u104 104),(R Z6925 u6 6),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z672,Z3824,Z672,Z672⟩,⟨(R u27 Z1402 27),Z4570,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5356,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3076,(R (R Z7160 u46 46) u54 54),Z3076,Z3076⟩⟩,⟨⟨(R u72 Z812 72),Z4112,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1614,Z4698,Z1614,Z1614⟩,⟨(R Z2592 u98 98),Z5751,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3251,(R Z7337 u46 46),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3277,(R (R Z7463 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z904 u22 22),Z4156,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4907,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,Z5829,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z334 72),Z3432,(R (R (R Z7806 u40 40) u46 46) u104 104),(R u72 Z334 72)⟩,⟨(R u86 Z1134 86),Z4292,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u34 Z2132 34),Z5060,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u86 Z2792 86),Z6748,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z565,Z3619,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4480,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2257,Z5228,Z2257,Z2257⟩,⟨(R u121 Z2933 121),(R (R Z7003 u6 6) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z726,Z3868,Z726,Z726⟩,⟨(R u94 Z1476 94),Z4610,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2442,Z5526,Z2442,Z2442⟩,⟨(R u121 Z3136 121),(R Z7209 u46 46),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3298,(R (R Z7544 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u91 Z964 91),Z4188,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,Z4928,Z1813,Z1813⟩,⟨Z2663,(R Z6036 u6 6),Z2663,Z2663⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3462,(R (R Z7837 u46 46) u54 54),(R (R u72 Z403 72) u104 104)⟩,⟨Z1158,Z4380,Z1158,Z1158⟩,⟨Z2175,Z5103,Z2175,Z2175⟩,⟨Z2840,(R (R Z6848 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z600,Z3718,Z600,Z600⟩,⟨(R u27 Z1371 27),Z4514,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2273,Z5256,Z2273,Z2273⟩,⟨(R u57 Z2953 57),(R (R Z7035 u6 6) u54 54),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,Z4052,Z770,Z770⟩,⟨(R u94 Z1542 94),Z4642,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2477,Z5596,Z2477,Z2477⟩,⟨Z3192,(R Z7259 u46 46),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3315,(R (R Z7652 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1014,Z4224,Z1014,Z1014⟩,⟨Z1854,Z4986,Z1854,Z1854⟩,⟨Z2682,Z6332,Z2682,Z2682⟩⟩,⟨⟨Z472,Z3519,Z472,Z472⟩,⟨Z1201,Z4414,Z1201,Z1201⟩,⟨Z2221,Z5130,Z2221,Z2221⟩,⟨(R Z2881 u54 54),(R (R (R Z6893 u6 6) u40 40) u104 104),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z618,Z3775,Z618,Z618⟩,⟨(R u91 Z1390 91),Z4546,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z5296,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7110 u40 40) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z793,Z4088,Z793,Z793⟩,⟨(R u27 Z1572 27),Z4674,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2563 u54 54),Z5691,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3220,(R Z7287 u54 54),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3352,(R (R (R Z7773 u40 40) u54 54) u104 104),(R u72 Z185 72)⟩,⟨Z1040,Z4260,Z1040,Z1040⟩,⟨(R u101 Z1995 101),Z5021,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2698,(R Z6630 u46 46),Z2698,Z2698⟩⟩,⟨⟨Z509,Z3574,Z509,Z509⟩,⟨(R u72 Z1237 72),Z4448,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2237,Z5173,Z2237,Z2237⟩,⟨(R Z2910 u104 104),(R Z6937 u6 6),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R (R Z697 u6 6) u30 30) u46 46),Z3829,(R (R (R Z697 u6 6) u30 30) u46 46),(R (R (R Z697 u6 6) u30 30) u46 46)⟩,⟨(R u91 Z1422 91),Z4578,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z5363,Z2415,Z2415⟩,⟨Z3092,Z7175,Z3092,Z3092⟩⟩,⟨⟨(R u72 Z817 72),Z4120,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1628 u30 30),Z4706,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2600,Z5761,Z2600,Z2600⟩,⟨Z3260,(R (R (R Z7371 u40 40) u46 46) u104 104),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3281,(R Z7468 u46 46),(R u65 Z29 65)⟩,⟨(R u86 Z920 86),Z4164,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u38 (R u34 Z1724 34) 38),Z4912,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2651,Z5850,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z381 72),Z3437,(R (R Z7811 u40 40) u104 104),(R u72 Z381 72)⟩,⟨(R u94 (R u86 Z1138 86) 94),Z4300,(R u94 (R u86 Z1138 86) 94),(R u94 (R u86 Z1138 86) 94)⟩,⟨Z2150,Z5065,Z2150,Z2150⟩,⟨Z2806,(R Z6758 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,⟨(R Z1330 u30 30),Z4488,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2261,Z5239,Z2261,Z2261⟩,⟨(R u121 Z2939 121),(R (R (R Z7012 u6 6) u40 40) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z737,Z3876,Z737,Z737⟩,⟨(R u94 (R u86 Z1528 86) 94),Z4618,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R (R Z2457 u40 40) u46 46),Z5545,(R (R Z2457 u40 40) u46 46),(R (R Z2457 u40 40) u46 46)⟩,⟨(R u121 Z3144 121),Z7213,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3302,Z7559,(R u65 Z69 65)⟩,⟨(R u91 Z977 91),Z4200,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z1820 34),Z4932,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2667,Z6109,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z411 1),Z3470,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1173,Z4388,Z1173,Z1173⟩,⟨Z2194,Z5110,Z2194,Z2194⟩,⟨Z2850,(R (R Z6856 u40 40) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z605,Z3724,Z605,Z605⟩,⟨(R u27 Z1377 27),Z4522,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z5269,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),Z7049,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,Z4060,Z774,Z774⟩,⟨(R u94 (R u86 Z1546 86) 94),Z4650,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2486 u104 104),Z5650,(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3196,(R (R (R Z7266 u40 40) u46 46) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z161,Z3320,(R (R (R Z7661 u40 40) u46 46) u104 104),Z161⟩,⟨Z1021,Z4232,Z1021,Z1021⟩,⟨(R (R Z1867 u98 98) u104 104),Z4993,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2686,(R (R Z6420 u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨Z481,Z3525,Z481,Z481⟩,⟨Z1219,Z4424,Z1219,Z1219⟩,⟨Z2225,Z5135,Z2225,Z2225⟩,⟨Z2887,(R Z6905 u6 6),Z2887,Z2887⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3786,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1394,Z4554,Z1394,Z1394⟩,⟨(R Z2380 u102 102),Z5310,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7146 u40 40) u46 46) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4096,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z4682,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,Z5700,Z2578,Z2578⟩,⟨Z3234,Z7300,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3359,Z7780,(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4268,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨(R u101 Z1999 101),Z5028,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2734 101),(R (R Z6661 u46 46) u54 54),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3579,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u86 Z1242 86),Z4456,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2241,Z5180,Z2241,Z2241⟩,⟨(R u57 Z2916 57),(R Z6942 u6 6),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z704,Z3835,Z704,Z704⟩,⟨(R u91 Z1426 91),Z4586,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2424,Z5378,Z2424,Z2424⟩,⟨Z3097,Z7186,Z3097,Z3097⟩⟩,⟨⟨(R u72 Z821 72),Z4128,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1632 u30 30),Z4714,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2619,Z5773,Z2619,Z2619⟩,⟨Z3265,Z7378,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3270,Z7422,(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z4142,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1645 94),Z4724,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2632,Z5787,Z2632,Z2632⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3390,(R (R Z7798 u40 40) u104 104),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1094,Z4278,Z1094,Z1094⟩,⟨(R u121 Z2100 121),Z5037,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2745 101),(R Z6715 u6 6),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3595,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u72 Z1247 72),Z4466,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2250,Z5195,Z2250,Z2250⟩,⟨(R u57 Z2925 57),(R Z6970 u6 6),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z712,Z3859,Z712,Z712⟩,⟨Z1446,Z4596,Z1446,Z1446⟩,⟨Z2430,Z5398,Z2430,Z2430⟩,⟨Z3102,(R Z7196 u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3291,(R (R Z7504 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z933,Z4174,Z933,Z933⟩,⟨Z1773,Z4918,Z1773,Z1773⟩,⟨Z2656,(R (R Z5923 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u72 Z390 72),Z3446,(R (R Z7820 u46 46) u54 54),(R u72 Z390 72)⟩,⟨Z1148,Z4310,Z1148,Z1148⟩,⟨(R Z2164 u98 98),Z5074,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6787 u46 46),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z588,Z3647,Z588,Z588⟩,⟨(R u94 Z1351 94),Z4498,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2266,Z5245,Z2266,Z2266⟩,⟨Z2946,(R Z7017 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z749,Z3882,Z749,Z749⟩,⟨(R u94 (R u86 Z1535 86) 94),Z4628,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2464,Z5588,Z2464,Z2464⟩,⟨(R (R Z3181 u30 30) u46 46),(R (R Z7230 u40 40) u104 104),(R (R Z3181 u30 30) u46 46),(R (R Z3181 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3308,(R (R (R Z7606 u40 40) u46 46) u104 104),(R u1 Z101 1)⟩,⟨Z999,Z4210,Z999,Z999⟩,⟨Z1828,Z4945,Z1828,Z1828⟩,⟨Z2675,(R Z6210 u46 46),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z441 65),Z3495,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1194,Z4400,Z1194,Z1194⟩,⟨Z2203,Z5120,Z2203,Z2203⟩,⟨Z2857,(R (R Z6861 u40 40) u104 104),Z2857,Z2857⟩⟩,⟨⟨Z611,Z3754,Z611,Z611⟩,⟨(R u91 Z1382 91),Z4532,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),Z5278,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z7066,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z780,Z4074,Z780,Z780⟩,⟨(R u27 Z1559 27),Z4660,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z5674,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3201,(R Z7275 u54 54),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3331,(R (R Z7666 u40 40) u104 104),(R Z167 u8 8)⟩,⟨Z1033,Z4242,Z1033,Z1033⟩,⟨(R u101 Z1897 101),Z4999,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2691,(R (R Z6602 u40 40) u104 104),Z2691,Z2691⟩⟩,⟨⟨Z500,Z3563,Z500,Z500⟩,⟨(R u86 (R u72 Z1230 72) 86),Z4434,(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨Z2230,Z5162,Z2230,Z2230⟩,⟨Z2896,(R (R Z6914 u6 6) u54 54),Z2896,Z2896⟩⟩,⟨⟨Z669,Z3794,Z669,Z669⟩,⟨(R u27 Z1399 27),Z4564,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z5345,Z2392,Z2392⟩,⟨Z3073,(R Z7152 u46 46),Z3073,Z3073⟩⟩,⟨⟨Z809,Z4106,Z809,Z809⟩,⟨(R u91 Z1597 91),Z4692,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2589,Z5736,Z2589,Z2589⟩,⟨Z3245,Z7330,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,Z7457,(R u65 Z22 65)⟩,⟨Z878,Z4150,Z878,Z878⟩,⟨Z1651,Z4732,Z1651,Z1651⟩,⟨Z2644,Z5799,Z2644,Z2644⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3415,(R (R (R Z7803 u40 40) u46 46) u104 104),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u94 (R u86 Z1130 86) 94),Z4286,(R u94 (R u86 Z1130 86) 94),(R u94 (R u86 Z1130 86) 94)⟩,⟨Z2117,Z5049,Z2117,Z2117⟩,⟨Z2781,Z6731,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z557 91),Z3616,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4474,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2254,Z5205,Z2254,Z2254⟩,⟨(R u121 Z2930 121),(R Z6980 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u94 Z717 94),Z3863,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1468 u30 30),Z4604,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2434,Z5516,Z2434,Z2434⟩,⟨(R u57 Z3112 57),Z7203,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3295,(R (R Z7541 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u27 Z951 27),Z4182,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R Z1788 u33 33) u39 39),Z4924,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2660,(R (R Z5998 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z400 72),Z3454,(R Z7830 u54 54),(R u72 Z400 72)⟩,⟨Z1152,Z4374,Z1152,Z1152⟩,⟨(R Z2168 u98 98),Z5083,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2836,Z6802,Z2836,Z2836⟩⟩,⟨⟨Z593,Z3713,Z593,Z593⟩,⟨(R u27 Z1365 27),Z4506,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2270,Z5252,Z2270,Z2270⟩,⟨(R u57 Z2950 57),(R (R Z7026 u6 6) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z760,Z3886,Z760,Z760⟩,⟨(R u94 Z1539 94),Z4636,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2471,Z5592,Z2471,Z2471⟩,⟨Z3186,Z7237,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3312,(R Z7612 u46 46),(R u65 Z118 65)⟩,⟨Z1008,Z4218,Z1008,Z1008⟩,⟨Z1838,Z4979,Z1838,Z1838⟩,⟨Z2679,Z6297,Z2679,Z2679⟩⟩,⟨⟨Z462,Z3512,Z462,Z462⟩,⟨Z1198,Z4408,Z1198,Z1198⟩,⟨Z2217,Z5125,Z2217,Z2217⟩,⟨Z2868,(R Z6872 u46 46),Z2868,Z2868⟩⟩,⟨⟨Z615,Z3762,Z615,Z615⟩,⟨(R u91 Z1387 91),Z4540,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z5293,Z2367,Z2367⟩,⟨(R u121 Z2982 121),Z7081,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z787,Z4082,Z787,Z787⟩,⟨(R u27 Z1566 27),Z4668,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z5684,Z2541,Z2541⟩,⟨Z3205,(R (R Z7280 u46 46) u54 54),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3339,(R (R (R Z7770 u40 40) u46 46) u104 104),(R u72 Z179 72)⟩,⟨Z1037,Z4250,Z1037,Z1037⟩,⟨(R u101 Z1902 101),Z5014,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2695,(R (R (R Z6618 u40 40) u54 54) u104 104),Z2695,Z2695⟩⟩,⟨⟨Z506,Z3569,Z506,Z506⟩,⟨Z1234,Z4442,Z1234,Z1234⟩,⟨Z2234,Z5169,Z2234,Z2234⟩,⟨Z2907,(R (R Z6926 u6 6) u46 46),Z2907,Z2907⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z3825,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u27 Z1403 27),Z4572,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5357,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3077,(R Z7162 u46 46),Z3077,Z3077⟩⟩,⟨⟨(R u72 Z814 72),Z4114,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1616,Z4700,Z1616,Z1616⟩,⟨(R Z2593 u98 98),Z5752,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3257,Z7341,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3278,(R (R Z7464 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R Z906 u22 22),Z4158,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4908,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2648,Z5840,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z335 72),Z3433,(R (R (R Z7807 u40 40) u46 46) u104 104),(R u72 Z335 72)⟩,⟨(R u94 (R u86 Z1135 86) 94),Z4294,(R u94 (R u86 Z1135 86) 94),(R u94 (R u86 Z1135 86) 94)⟩,⟨(R u34 Z2137 34),Z5061,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u86 Z2794 86),Z6750,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z566,Z3620,Z566,Z566⟩,⟨Z1307,Z4482,Z1307,Z1307⟩,⟨Z2258,Z5235,Z2258,Z2258⟩,⟨(R u121 Z2934 121),(R (R (R Z7009 u6 6) u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z728,Z3873,Z728,Z728⟩,⟨(R u94 Z1483 94),Z4612,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2445,Z5527,Z2445,Z2445⟩,⟨(R u121 Z3138 121),Z7210,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3299,(R Z7549 u54 54),(R u65 Z63 65)⟩,⟨(R u91 Z967 91),Z4190,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z4929,Z1814,Z1814⟩,⟨Z2664,(R Z6056 u6 6),Z2664,Z2664⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3463,(R Z7838 u46 46),(R (R u72 Z404 72) u104 104)⟩,⟨Z1160,Z4382,Z1160,Z1160⟩,⟨Z2181,Z5106,Z2181,Z2181⟩,⟨Z2841,(R Z6850 u46 46),Z2841,Z2841⟩⟩,⟨⟨Z602,Z3719,Z602,Z602⟩,⟨(R u27 Z1372 27),Z4516,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2274,Z5258,Z2274,Z2274⟩,⟨(R u57 Z2954 57),Z7037,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z771,Z4054,Z771,Z771⟩,⟨(R u94 (R u86 Z1543 86) 94),Z4644,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2480,Z5616,Z2480,Z2480⟩,⟨(R u94 Z3193 94),Z7261,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3316,(R Z7654 u46 46),(R u65 Z129 65)⟩,⟨Z1015,Z4226,Z1015,Z1015⟩,⟨Z1864,Z4988,Z1864,Z1864⟩,⟨Z2683,Z6341,Z2683,Z2683⟩⟩,⟨⟨Z473,Z3521,Z473,Z473⟩,⟨Z1206,Z4416,Z1206,Z1206⟩,⟨Z2222,Z5131,Z2222,Z2222⟩,⟨(R Z2884 u40 40),(R Z6900 u6 6),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z621,Z3776,Z621,Z621⟩,⟨(R u91 Z1391 91),Z4548,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2376 u102 102),Z5297,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7139 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,⟨(R u91 Z1580 91),Z4676,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2568,Z5693,Z2568,Z2568⟩,⟨Z3221,Z7292,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3353,(R (R Z7775 u40 40) u104 104),(R u72 Z186 72)⟩,⟨Z1041,Z4262,Z1041,Z1041⟩,⟨(R u101 Z1996 101),Z5022,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2699,(R Z6632 u46 46),Z2699,Z2699⟩⟩,⟨⟨Z510,Z3575,Z510,Z510⟩,⟨(R u86 (R u72 Z1239 72) 86),Z4450,(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨Z2238,Z5175,Z2238,Z2238⟩,⟨(R Z2911 u104 104),(R (R (R Z6938 u6 6) u40 40) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z701,Z3830,Z701,Z701⟩,⟨(R u91 Z1423 91),Z4580,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2416,Z5373,Z2416,Z2416⟩,⟨Z3094,Z7176,Z3094,Z3094⟩⟩,⟨⟨(R u72 Z818 72),Z4122,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R Z1629 u30 30),Z4708,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2615,Z5765,Z2615,Z2615⟩,⟨Z3262,(R (R Z7372 u40 40) u104 104),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3282,Z7469,(R u65 Z30 65)⟩,⟨(R u86 Z921 86),Z4166,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u34 Z1726 34),Z4913,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2652,Z5851,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z382 72),Z3439,(R (R (R Z7812 u40 40) u54 54) u104 104),(R u72 Z382 72)⟩,⟨(R u94 (R u86 Z1139 86) 94),Z4302,(R u94 (R u86 Z1139 86) 94),(R u94 (R u86 Z1139 86) 94)⟩,⟨Z2155,Z5066,Z2155,Z2155⟩,⟨Z2811,Z6759,Z2811,Z2811⟩⟩,⟨⟨Z580,Z3639,Z580,Z580⟩,⟨Z1331,Z4490,Z1331,Z1331⟩,⟨Z2262,Z5240,Z2262,Z2262⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7013 u6 6) u40 40) u54 54) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,⟨(R u94 Z1530 94),Z4620,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2458 u46 46),Z5547,(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3155,(R (R Z7219 u40 40) u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3303,(R (R Z7570 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z4202,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u34 Z1821 34),Z4934,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2670,(R (R Z6138 u40 40) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z417 1),Z3472,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1181,Z4390,Z1181,Z1181⟩,⟨Z2195,Z5113,Z2195,Z2195⟩,⟨Z2853,(R (R (R Z6857 u40 40) u46 46) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z606,Z3727,Z606,Z606⟩,⟨(R u91 Z1378 91),Z4524,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z5270,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),Z7052,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,Z4066,Z775,Z775⟩,⟨(R u94 Z1549 94),Z4652,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2487 u104 104),Z5665,(R Z2487 u104 104),(R Z2487 u104 104)⟩,⟨(R u94 Z3197 94),(R (R (R Z7269 u40 40) u54 54) u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3321,(R (R Z7662 u40 40) u104 104),(R Z162 u8 8)⟩,⟨Z1022,Z4234,Z1022,Z1022⟩,⟨(R (R Z1870 u98 98) u104 104),Z4994,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2687,(R (R Z6462 u40 40) u104 104),Z2687,Z2687⟩⟩,⟨⟨Z489,Z3540,Z489,Z489⟩,⟨(R (R Z1224 u8 8) u22 22),Z4426,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2226,Z5136,Z2226,Z2226⟩,⟨Z2889,(R (R (R Z6909 u6 6) u40 40) u104 104),Z2889,Z2889⟩⟩,⟨⟨Z647,Z3787,Z647,Z647⟩,⟨(R u27 Z1395 27),Z4556,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2381 u102 102),Z5328,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7147 u40 40) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z804,Z4098,Z804,Z804⟩,⟨(R u91 Z1590 91),Z4684,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2580,Z5705,Z2580,Z2580⟩,⟨Z3236,Z7303,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3382,(R Z7783 u46 46),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4270,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R u101 Z2000 101),Z5029,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2736 101),(R (R Z6662 u46 46) u54 54),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3589,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u86 (R u72 Z1243 72) 86),Z4458,(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨Z2242,Z5181,Z2242,Z2242⟩,⟨(R u57 Z2917 57),(R Z6945 u6 6),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z706,Z3837,Z706,Z706⟩,⟨(R u91 Z1427 91),Z4588,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2425,Z5379,Z2425,Z2425⟩,⟨Z3098,Z7187,Z3098,Z3098⟩⟩,⟨⟨Z822,Z4134,Z822,Z822⟩,⟨(R u94 Z1635 94),Z4716,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2621,Z5775,Z2621,Z2621⟩,⟨Z3266,(R (R Z7385 u46 46) u54 54),Z3266,Z3266⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42714 ok42714)
