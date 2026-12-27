import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8707755005684329529380) (lf 57349)) (node (lf 123705863905425) (lf 92368640770088) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819226783) (lf 1112492473059868708) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 122055320911886) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 110512261243017) (lf 3440961) (lf 8191345268403510935620) (lf 110512261243017)) (node (lf 828755251310133384) (lf 900812294920142876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023109831) (lf 5903597689503081414664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16913375436) (lf 8781650056275731136526) (lf 16913375436) (lf 16913375436))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 1008923970718318636) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 7305793433487435923464) (lf 14295916741) (lf 14295916741)) (node (lf 7852564533) (lf 129755660517446) (lf 7852564533) (lf 7852564533))) (node (node (lf 990879889489084556) (lf 954870335466537012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845873339) (lf 98415686582284) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057693) (lf 8117288045344570212364) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 738678305187987488) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3244303) (lf 9445804912619148918820) (lf 1597587)) (node (lf 55528088969251) (lf 123154966773804) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691323553) (lf 990895278289027123) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497681093) (lf 720654011073822734) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 918820095555379332) (lf 3260747) (lf 8707854103567829532742) (lf 918820095555379332)) (node (lf 59926403915789) (lf 9150395794262824747036) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679555) (lf 103363220307976) (lf 1679555) (lf 1679555)) (node (lf 1144045712428351662) (lf 140747824168986) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805780631) (lf 107214867136570) (lf 10805780631) (lf 10805780631)) (node (lf 466995) (lf 1008916280579457088) (lf 466995) (lf 466995)) (node (lf 122609976631447) (lf 8191345235418162102280) (lf 122609976631447) (lf 122609976631447)) (node (lf 974935) (lf 140753327095916) (lf 974935) (lf 974935))) (node (node (lf 88521357615255) (lf 126457260564582) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860061) (lf 10335182874) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 8117360102938608271372) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445881521099734106334) (lf 8707709967489032486944) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3178785) (lf 999895880608383024) (lf 1105927)) (node (lf 1026913085091496068) (lf 1144019868133081152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602264933327044768) (lf 1112519963132674118) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6912794663) (lf 7305703364793423233038) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908614) (lf 3178845) (lf 1153051255569743952) (lf 783713206245908614)) (node (lf 11745419407) (lf 963857187447603230) (lf 11745419407) (lf 11745419407)) (node (lf 7449747535) (lf 8781343808202534502408) (lf 7449747535) (lf 7449747535)) (node (lf 1056817) (lf 120957285662756) (lf 1056817) (lf 1056817))) (node (node (lf 102814874558611) (lf 878300893853155356) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023615) (lf 1117018065336205412) (lf 2023615) (lf 2023615)) (node (lf 14295834777) (lf 639588118269378572) (lf 14295834777) (lf 14295834777)) (node (lf 16980599003) (lf 8191147086930162090010) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191075032088930599054) (lf 1117018065000661092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187741) (lf 16577691740) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862875) (lf 8781532961585907662860) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658067577) (lf 8707854082677108604960) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 8781641074365243818044) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 1026943870007279712) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 1112519964743286878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827433) (lf 8781532962685419290638) (lf 827433) (lf 827433))) (node (node (lf 720655664502898824) (lf 3178861) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362477609) (lf 1008916278968844328) (lf 4362477609) (lf 4362477609)) (node (lf 1728595) (lf 8191093033839028895752) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 12617121852) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569883) (lf 107213658357800) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622745) (lf 1112479277041090568) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 129751768203276) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768237) (lf 990876586591518746) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516225564) (lf 864776900026302492) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 135800021450778) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051153) (lf 9445723834631716569100) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751841) (lf 8781442902787499622436) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 999889283538616356) (lf 548871)) (node (lf 8264866511433774596240) (lf 1008898685172187176) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221944865) (lf 1112510065246175268) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248821409) (lf 6051225688587089690638) (lf 17248821409) (lf 17248821409))) (node (node (lf 7379454317793297612932) (lf 3195205) (lf 8707863109667572662340) (lf 7379454317793297612932)) (node (lf 1425570) (lf 9150341751067296202780) (lf 1425570) (lf 1425570)) (node (lf 8486466154191170060422) (lf 7231763262812585050120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960495) (lf 9445804900524521013262) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 1144050653250650156) (lf 1466515) (lf 1466515)) (node (lf 134705007206597) (lf 8707745983091911983112) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 14898937936) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282853224588) (lf 1144021519816441908) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16845856923) (lf 1112518859728715788) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441861148) (lf 9445453618654073847820) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872510601273245884) (lf 8781388857392947822624) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 872488965) (lf 3375385) (lf 7305793455477668479024) (lf 872488965)) (node (lf 55528894341157) (lf 837768496401563700) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728441) (lf 1112497972765573188) (lf 141300197728441) (lf 141300197728441)) (node (lf 134706081079461) (lf 8781370833098833657870) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1171471) (lf 3211601) (lf 8781650087062056714310) (lf 1171471)) (node (lf 61026184060943) (lf 9298023790048298139676) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 120955406614536) (lf 1794243) (lf 1794243)) (node (lf 1056879) (lf 107762877497376) (lf 1056879) (lf 1056879))) (node (node (lf 12416458905) (lf 117660831580246) (lf 12416458905) (lf 12416458905)) (node (lf 417815) (lf 9298167925027583557696) (lf 417815) (lf 417815)) (node (lf 16711868629) (lf 8707863076682223829000) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 720660608143589402) (lf 2023639) (lf 2023639))) (node (node (lf 88521357582479) (lf 139651399532611) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221912093) (lf 11811577904) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976408625308) (lf 7231970430594467725324) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9408965512754617893054) (lf 8191237162221244547104) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 8781641067768174051376) (lf 4764803079)) (node (lf 1368103) (lf 126457260146790) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 120958292295760) (lf 1614019) (lf 1614019)) (node (lf 1108016365720846534) (lf 8707655914397899292686) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 927837191354310790) (lf 3342685) (lf 9445732885811436437596) (lf 927837191354310790)) (node (lf 16040452239) (lf 8265006123018195828766) (lf 16040452239) (lf 16040452239)) (node (lf 5302181903) (lf 7305631303900850290696) (lf 5302181903) (lf 5302181903)) (node (lf 958563) (lf 140748495257636) (lf 958563) (lf 958563))) (node (node (lf 120409073901723) (lf 1008913529384468508) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 1144052857240010876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950489) (lf 8781289767206029213708) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 882790194729222170) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140077751713934) (lf 1144040762276560998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021021) (lf 15839158380) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025097375) (lf 8191246158425383026700) (lf 123710025097375) (lf 123710025097375)) (node (lf 8658067521) (lf 8781650066171335786528) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1188972293469052934) (lf 3424567) (lf 9445804925813288452156) (lf 1188972293469052934)) (node (lf 31338833158153) (lf 1117018061578109028) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 1153057310265835630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 8191246159524894654478) (lf 7449976939) (lf 7449976939))) (node (node (lf 792721505079361672) (lf 3482023) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783057) (lf 1135017068535447592) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698586323) (lf 7231916385199915925512) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 130854501072956) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 1035935127954047016) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 135798813491208) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 7231817308207136849932) (lf 14832853147) (lf 14832853147)) (node (lf 139105067180221) (lf 1153006175592775706) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521357598865) (lf 1026906486611935260) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228341807) (lf 792721498770374688) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 8781713105571002810380) (lf 53332689952801) (lf 53332689952801)) (node (lf 1157564759124410592) (lf 8707709969688055742500) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 8191345250811324891172) (lf 1106053)) (node (lf 8265006124671490523280) (lf 1134999474738790440) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268288241712) (lf 846773490995847216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369789603) (lf 7305604285601620901902) (lf 15369789603) (lf 15369789603))) (node (node (lf 122891) (lf 3342661) (lf 9445795923012080205892) (lf 122891)) (node (lf 33538393350181) (lf 109961632120860) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512009) (lf 8190993954647226564616) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324271) (lf 103364428267546) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642887) (lf 107212585435160) (lf 14429642887) (lf 14429642887)) (node (lf 11363716797751741530148) (lf 9298023803242437673012) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104422856248672278) (lf 8117459179931387346952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 122060555403356) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 109964250579008) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026797) (lf 9529876494) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766869) (lf 738667310071709708) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711704186634616894) (lf 792721500716531744) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 8707746005082144538672) (lf 4630618117)) (node (lf 99517145063587) (lf 864793392700719162) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 1112511166905303108) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 7231862345302922264590) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9961593105863866925062) (lf 3342673) (lf 9445804931310846591046) (lf 9961593105863866925062)) (node (lf 12819243183) (lf 1144024266984898588) (lf 12819243183) (lf 12819243183)) (node (lf 13758931085) (lf 140746616209416) (lf 13758931085) (lf 13758931085)) (node (lf 7449747505) (lf 129753110380576) (lf 7449747505) (lf 7449747505))) (node (node (lf 32437673631771) (lf 136352529252472) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 9372081002112122585152) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 9445795890026731372552) (lf 15101255833) (lf 15101255833)) (node (lf 17249018041) (lf 7231862351899992031258) (lf 17249018041) (lf 17249018041))) (node (node (lf 122608365609119) (lf 1135023667417153620) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810925) (lf 16577495108) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 8707709956493916209164) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 891800692518862880) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 7305793462074738245692) (lf 10134560903)) (node (lf 11745435815) (lf 1008922874427998292) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 135805524607056) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 8117414147233648443406) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88520417992841) (lf 3318163) (lf 8781713150650979549278) (lf 88520417992841)) (node (lf 1450033) (lf 109962437427240) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 8781370829800298774536) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 11811815472) (lf 2023669) (lf 2023669))) (node (node (lf 981886983818403986) (lf 1144021518205829148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 9372081032898448162936) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227672) (lf 90169349013516) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889492541) (lf 8781532969282489057306) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53328528793629) (lf 864774701003046936) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971869) (lf 17180917811) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579551) (lf 990868890010124300) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926620958785) (lf 9445804910420125663264) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 92919001325703) (lf 3391803) (lf 8707755023276515573828) (lf 92919001325703)) (node (lf 92919941079177) (lf 1144050654458658936) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736546106338197510) (lf 630578719991365640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693613) (lf 990869989521752078) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 97318457376912) (lf 9372080988917983051816) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569875) (lf 8191147077034557440008) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 107214866432044) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 1153057303420731400) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698569883) (lf 8191048000041778364428) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719037) (lf 9445723842328297963546) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454623) (lf 1144000076923781148) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 135800424103968) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313249) (lf 87970459942926) (lf 70925010313249) (lf 70925010313249)) (node (lf 1157564758855778496) (lf 8117450188125295378468) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 8707863092075386617892) (lf 1204359)) (node (lf 15235063971) (lf 102264245534764) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228420168508112928) (lf 135801497845808) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7315693637) (lf 6051252710184853962766) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206988890263601156) (lf 3342663) (lf 1062958370958999622) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 1134992876326191132) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 84671522357256) (lf 876623) (lf 876623)) (node (lf 139654017630414) (lf 120956614574106) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1261038684137005078) (lf 107213659177000) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 9002857885867424759972) (lf 9298276004821570879540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 999873890375827464) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040562678857908) (lf 129757271130206) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882882575) (lf 1135014321366990912) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504349) (lf 846754799298174990) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 8781388846397831544844) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304358887615) (lf 8781442900588476366880) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221568645) (lf 3326235) (lf 8191246178216592326704) (lf 13221568645)) (node (lf 125905424130181) (lf 954868683783176256) (lf 125905424130181) (lf 125905424130181)) (node (lf 7121298999747529801888) (lf 108863664291910) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099008066820014244) (lf 8191093037137563779086) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 96216999387271) (lf 3359063) (lf 1153042459476590672) (lf 96216999387271)) (node (lf 131403519221927) (lf 9372062967922403770396) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 7305604282303086018568) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8657936465) (lf 103365099356196) (lf 8657936465) (lf 8657936465))) (node (node (lf 85232590957989897477251082) (lf 109964250251288) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 1035951073020133472) (lf 1466535) (lf 1466535)) (node (lf 15101239497) (lf 6051171644292049518604) (lf 15101239497) (lf 15101239497)) (node (lf 8389615723) (lf 7231916395095520575514) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606218076303) (lf 1117015865977405536) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919687708) (lf 974928) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 105785658228184424664186910) (lf 882782498147827724) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70927023808577) (lf 1062937480238071840) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 8117459208518689669180) (lf 11208351879)) (node (lf 11745419399) (lf 1026938372449140822) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 140754065293392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 991335) (lf 882783597659455502) (lf 991335) (lf 991335))) (node (node (lf 97316510998665) (lf 3514795) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477615) (lf 900825489865179176) (lf 4362477615) (lf 4362477615)) (node (lf 14966972559) (lf 7231862342004387381256) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 130853695766576) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 963877533244899358) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 16577003528) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 108861046964236) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8191246166121964421146) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 53328528777241) (lf 85771571003420) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135012671898730652) (lf 738675004706947098) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9371954918371161129118) (lf 1152998479011381260) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002305) (lf 792723699739787300) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110512261111941) (lf 3277117) (lf 999906875724660804) (lf 110512261111941)) (node (lf 101716168319113) (lf 8265006119719660945432) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007486189767) (lf 8781280757807751200776) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104127590605) (lf 8707854072781503954958) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910035) (lf 3539321) (lf 1677910035) (lf 1677910035)) (node (lf 1466419) (lf 864793387331960876) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 7305757404690416893960) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131061) (lf 140750642741316) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682637) (lf 125357412614188) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104750433446281242) (lf 1112479277309526028) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332555817045) (lf 6936696424625011425292) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 9445795899922336022554) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 106113677893777) (lf 963857191340261406) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114341567) (lf 1112519960582537248) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490653) (lf 107761669537806) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227907) (lf 9445615761434799013924) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3358983) (lf 8781541981979301953572) (lf 155653)) (node (lf 123708011454617) (lf 783718703803252776) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 90167940087844) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 129751902421006) (lf 17248821469) (lf 17248821469))) (node (node (lf 6198790635083801870468) (lf 3522881) (lf 8707854102468317904964) (lf 6198790635083801870468)) (node (lf 828759099802173576) (lf 8264898035527627112476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489772093634) (lf 6051171642093026263048) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554371768524) (lf 9445732842930482954254) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 1144031961552699436) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 882780299124572168) (lf 14832804037) (lf 14832804037)) (node (lf 7852433461) (lf 130855172161606) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282853224602) (lf 1008913530995081268) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138001394393243) (lf 135799081926668) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 8191075021639542636556) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 8117306070738196004896) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597603) (lf 3260687) (lf 7231970450385677025328) (lf 1597603)) (node (lf 29140078370853) (lf 125353990062124) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 990895284127760444) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681061) (lf 8117288046444081840142) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 112159850864772) (lf 3293515) (lf 8781641079862801956934) (lf 112159850864772)) (node (lf 59927477723149) (lf 7084387479601361141788) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 107761266884616) (lf 1794253) (lf 1794253)) (node (lf 909421) (lf 90170691190816) (lf 909421) (lf 909421))) (node (node (lf 10268893321) (lf 107215269789760) (lf 10268893321) (lf 10268893321)) (node (lf 516153) (lf 1144024269400817728) (lf 516153) (lf 516153)) (node (lf 118211661586583) (lf 8707854069482969071624) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040055) (lf 140753461313646) (lf 2040055) (lf 2040055))) (node (node (lf 88521357615247) (lf 136352865214584) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977645) (lf 10737836064) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 8191147079233580695564) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445881521099734106302) (lf 8781496943784004911136) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1006706695) (lf 3211553) (lf 1071953475720052784) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 117661167124566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602263833815416992) (lf 1153030368271532102) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563297027211302) (lf 792711605111881742) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927828394321764486) (lf 3195229) (lf 1153052355081388112) (lf 927828394321764486)) (node (lf 16040452263) (lf 1008893184392396830) (lf 16040452263) (lf 16040452263)) (node (lf 5436465167) (lf 9445426594857286320136) (lf 5436465167) (lf 5436465167)) (node (lf 663601) (lf 122056797306916) (lf 663601) (lf 663601))) (node (node (lf 120409073885339) (lf 878307490923020316) (lf 120409073885339) (lf 120409073885339)) (node (lf 1368215) (lf 1144039663100477540) (lf 1368215) (lf 1368215)) (node (lf 16711852185) (lf 8117206980551277395980) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 8707655920994969059354) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104918) (lf 1135032463510175844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 14898937907) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025195679) (lf 9445615748240659480588) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889590881) (lf 8781641058972081029152) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122313) (lf 3522869) (lf 8707863105269526151228) (lf 1122313)) (node (lf 2751782921) (lf 1117015862554853472) (lf 2751782921) (lf 2751782921)) (node (lf 7822338331541218279556) (lf 1071986461673111660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8120999977) (lf 9445615749340171108366) (lf 8120999977) (lf 8120999977))) (node (node (lf 792713258540826760) (lf 3195245) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11215908654132681343016) (lf 1026930677478359080) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167571) (lf 8707601867903835865096) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 120958896275516) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477261) (lf 878300894658461736) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 1112485874110955528) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 130851279847436) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768221) (lf 999883785980477466) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10625756967207516209176) (lf 109961632940060) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592303) (lf 990876586591281178) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329693) (lf 8707863078881247084556) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224751809) (lf 7231970443788607258660) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 1062939679261327396) (lf 286739)) (node (lf 8265006124671624773784) (lf 1026913083681701928) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 1112511164757819428) (lf 70922862567473) (lf 70922862567473)) (node (lf 1153045214564941984) (lf 6493947546356924235790) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7379454317793767399558) (lf 3227973) (lf 8781650085962545086532) (lf 7379454317793767399558)) (node (lf 1523886) (lf 810733698323677212) (lf 1523886) (lf 1523886)) (node (lf 8486466157489704943750) (lf 7305550239107557474312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735143) (lf 87971265249306) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 1144024268192858158) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 8781532959386884407304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114357) (lf 15838576720) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 109964250529850) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1112519959240359948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 6493992581253686394892) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 9445471644047699640352) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 882802289357127728) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 864790094165835828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 107764152664132) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497435301) (lf 9445453619753585475598) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 25840603750407) (lf 3244369) (lf 9445732873716808532038) (lf 25840603750407)) (node (lf 11142328850567662002214) (lf 1026930676673052700) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 119860593524930) (lf 122054918258696) (lf 119860593524930) (lf 119860593524930)) (node (lf 909393) (lf 108862389141536) (lf 909393) (lf 909393))) (node (node (lf 12416393353) (lf 123158389719136) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123072213014) (lf 9371954901322555981888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 8781650052977196253192) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 8707583863400931000346) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122606352326807) (lf 139651400097918) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311917) (lf 16577331248) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 7305757406889440149516) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 8707745996286051516448) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 8707863098672456384560) (lf 4764852231)) (node (lf 3154452519) (lf 136352864796792) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 135804450734160) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846502) (lf 8781442890692871716878) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 79724190736521) (lf 3162463) (lf 8781713149551467921500) (lf 79724190736521)) (node (lf 131403384938639) (lf 1026930676807270430) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862223) (lf 8117288043145546956808) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 103365904662576) (lf 958547) (lf 958547))) (node (node (lf 837756402579759250) (lf 1035935127148740636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 9150621006130030886998) (lf 1515577) (lf 1515577)) (node (lf 16711753881) (lf 9445372553860781031436) (lf 16711753881) (lf 16711753881)) (node (lf 1144052860663316666) (lf 8117450182627737239578) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 16577822828) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862815) (lf 8707754992490189996044) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889394241) (lf 9445732852826087604256) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188972293469052932) (lf 3473719) (lf 891820483728162884) (lf 1188972293469052932)) (node (lf 2751766537) (lf 1135032460087623780) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (node (lf 13355992209000642732130) (lf 8707754993589701623822) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 1144024267790204968) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 7305703361494888349704) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 140750105870396) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 1116999921246863400) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 1112510063367127048) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 7305604284502109274124) (lf 14967070931) (lf 14967070931)) (node (lf 139105067049149) (lf 8191345245313766752282) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 106113677910169) (lf 1035913685866692636) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 846764694902824992) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329633) (lf 9445795892225754628108) (lf 70925010329633) (lf 70925010329633)) (node (lf 1157564759124410560) (lf 8781496945983028166692) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 8707854084876131860516) (lf 1204357)) (node (lf 1335331) (lf 1144006673993547816) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241696) (lf 1112496871911751728) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504007331) (lf 693632413309550606) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3162439) (lf 9445804930211334963268) (lf 221195)) (node (lf 26941055082509) (lf 954848888547016732) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 8707502788712033533960) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452495) (lf 107762474844186) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7895918115861830975622) (lf 85771571191836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 1144024268595511348) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 8191246156226359771144) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547861) (lf 129757136912476) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636831121423) (lf 1008913531800387648) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026781) (lf 16577052686) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 8117306059743079727116) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358985967) (lf 8117360113933724549152) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 8781532981377116962864) (lf 4630814725)) (node (lf 125905424130211) (lf 1026922979286351930) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695665) (lf 1071964475467087940) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062975421309026468) (lf 7305649321597894688782) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9961593105864873598986) (lf 3391829) (lf 999920069864292432) (lf 9961593105864873598986)) (node (lf 11879702671) (lf 9371954881531346681884) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 6051225685288554807304) (lf 15906611405) (lf 15906611405)) (node (lf 1056877) (lf 130852622024736) (lf 1056877) (lf 1056877))) (node (node (lf 32437673615379) (lf 138551552508028) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515671) (lf 1144030867007455316) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 9445804897225986129928) (lf 16711868617) (lf 16711868617)) (node (lf 1153058410315284664) (lf 738675006653104154) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421577519247) (lf 1008923977362178134) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 13288128563) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 8781496932788888633356) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 9445624766435030515744) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 8117450201319434911804) (lf 11208302727)) (node (lf 15503532199) (lf 1026937272937513044) (lf 15503532199) (lf 15503532199)) (node (lf 1459221260487139394) (lf 130849266335795) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 843877) (lf 8191201123528620867598) (lf 843877) (lf 843877))) (node (node (lf 97316511015049) (lf 3342687) (lf 9445795937305731367006) (lf 97316511015049)) (node (lf 26941189365801) (lf 1008898681950535720) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 9445453616455050592264) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 120958090969136) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952621714) (lf 86865915248670) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 2023475) (lf 8120639541) (lf 8120639541)) (node (lf 1117010369560772760) (lf 96766418878476) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889361469) (lf 9445615755937240875034) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 35736342749209) (lf 109961364504600) (lf 35736342749209) (lf 35736342749209)) (node (lf 864795044787683484) (lf 17181335680) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9371954918371161194702) (lf 999876089399083020) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8657838145) (lf 6936768495413189017636) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 84122371432581) (lf 3440955) (lf 8781541999571487998020) (lf 84122371432581)) (node (lf 97318121824393) (lf 7084252369413516525592) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736550504384708614) (lf 8117197971152999383048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389500973) (lf 999877188910710798) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 837768490630152236) (lf 105564995960976) (lf 105564995960976)) (node (lf 8043744303020015894674) (lf 8707655911099364409352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 122058944790596) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 107215269134380) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 1112467182681440268) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 8707556834106585333772) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653533) (lf 8707863086577828479002) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521223381137) (lf 756691608480841758) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575611) (lf 990879885126164512) (lf 12953575611) (lf 12953575611)) (node (lf 70925010214945) (lf 90169483231246) (lf 70925010214945) (lf 70925010214945)) (node (lf 1157563659344150720) (lf 8191237164420267802660) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 9445732855025110859812) (lf 1335431)) (node (lf 1368227) (lf 105562780467244) (lf 1368227) (lf 1368227)) (node (lf 106115691421873) (lf 990888681219186736) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 6493974567954688507918) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206988891270258698) (lf 3162443) (lf 1071965570347958342) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 6862999529118679597084) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 87970057289736) (lf 876635) (lf 876635)) (node (lf 139654017630382) (lf 122056126218266) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1261038683667218440) (lf 13087408172) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1098981675520925874) (lf 9372062981116543303732) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038103) (lf 1062924286098538504) (lf 14967038103) (lf 14967038103)) (node (lf 991351) (lf 130856782774366) (lf 991351) (lf 991351))) (node (node (lf 52231030431759) (lf 1144021520621748288) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860085) (lf 990869989521514510) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 7231916387398939181068) (lf 139103322218653) (lf 139103322218653)) (node (lf 140204578824415) (lf 7231970441589584003104) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 8707755012281399296048) (lf 11074117765)) (node (lf 125906229436549) (lf 1008911879311720512) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 135802974240838) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 8707601871202370748430) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3408215) (lf 1071978764487606352) (lf 96217938927759)) (node (lf 105015240155279) (lf 756691601769955358) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 693629114774667272) (lf 1695823) (lf 1695823)) (node (lf 8657936433) (lf 107763145932836) (lf 8657936433) (lf 8657936433))) (node (node (lf 85232590957988797898440714) (lf 954870333587488792) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 1135030264822464608) (lf 1466519) (lf 1466519)) (node (lf 16711950549) (lf 6493893502061884063756) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 7305703371390492999706) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 1135030264486920288) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919622172) (lf 2023504) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 8117450174931155845132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658083937) (lf 1071944679627030560) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 8781541995173441486908) (lf 13355835527)) (node (lf 15503581351) (lf 1117010364996714582) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 1062970465587003443) (lf 125907840344261) (lf 125907840344261)) (node (lf 843817) (lf 8117450176030667472910) (lf 843817) (lf 843817))) (node (node (lf 97317584773261) (lf 3359079) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416605737) (lf 8265006128515753967656) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714383) (lf 7305649318299359805448) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 140749300564016) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 1008913529518686238) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 1112473779482869768) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 9395896332) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672121417788) (lf 8707755000186771390490) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 53330676293661) (lf 783712106733486108) (lf 53330676293661) (lf 53330676293661)) (node (lf 1135011022429913244) (lf 792718200235491354) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9371954918370892693662) (lf 8191345237617185357836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358969569) (lf 8117360116132747804708) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 92919001391241) (lf 3309885) (lf 1062957271447371844) (lf 92919001391241)) (node (lf 101716705222793) (lf 1144024266716463128) (lf 101716705222793) (lf 101716705222793)) (node (lf 113812943986823) (lf 9445363544462503018504) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554371768524) (lf 8781641049076476379150) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 1135009369000722476) (lf 434227) (lf 434227)) (node (lf 1531287651155091538) (lf 8117414143935113560072) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389566565) (lf 13288210502) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719763613) (lf 136352529055788) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819341499) (lf 1112485874379390988) (lf 12819341499) (lf 12819341499)) (node (lf 53332555816989) (lf 7231844329804901122060) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 6493992592248802672672) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863938193) (lf 1008893187614048286) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325103) (lf 1112485875990003748) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 108861181181966) (lf 123710025212065) (lf 123710025212065)) (node (lf 3252619) (lf 891802891542118436) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 9445624768634053771300) (lf 155655)) (node (lf 123708011454609) (lf 864783497096069160) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325151) (lf 135800692539428) (lf 17114325151) (lf 17114325151)) (node (lf 15101304993) (lf 130851414065166) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 8781641078763290329156) (lf 7379382255801213173892)) (node (lf 828759099802157192) (lf 8412471988117571960860) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7896134315035445444742) (lf 6493893499862860808200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 8781713106670514438158) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3506557) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 1035951066443415596) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 8117450172732132589576) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 140750776959046) (lf 16980582645) (lf 16980582645))) (node (node (lf 8117414157133615939724) (lf 1026927929504596020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325083) (lf 1112510063635562508) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441861204) (lf 8707583855704349605900) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513899808129212) (lf 8191093047033168429088) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 873787397950718084) (lf 3326223) (lf 8191201142220318539824) (lf 873787397950718084)) (node (lf 55528357437477) (lf 136349106503724) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 1112510066856788028) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 8191075022739054264334) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112160656195725) (lf 3342667) (lf 9445723866517553774662) (lf 112160656195725)) (node (lf 11068532865974057410596) (lf 900825489059872796) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695939) (lf 108860778528776) (lf 1695939) (lf 1695939)) (node (lf 7449976913) (lf 96767761055776) (lf 7449976913) (lf 7449976913))) (node (node (lf 101715631349897) (lf 13423370384) (lf 101715631349897) (lf 101715631349897)) (node (lf 516147) (lf 8412724209487914467392) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 8781641045777941495816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089207) (lf 6051252716781923729434) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282395) (lf 138551888470140) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977629) (lf 12013797408) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811278492) (lf 8707655913298387664908) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445881521099733975230) (lf 882793493264105504) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543577607) (lf 3277089) (lf 8191345257408394657840) (lf 1543577607)) (node (lf 1026919682161262724) (lf 123158725263456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 1153057307581481030) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 8117360104038119899150) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 927837190414786694) (lf 3244381) (lf 8707863122861712195676) (lf 927837190414786694)) (node (lf 12819226767) (lf 1116979577059901470) (lf 12819226767) (lf 12819226767)) (node (lf 6375989319) (lf 6051252706886319079432) (lf 6375989319) (lf 6375989319)) (node (lf 8657707057) (lf 129753378816036) (lf 8657707057) (lf 8657707057))) (node (node (lf 102815008776339) (lf 954870333855924252) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023591) (lf 1117019164847833190) (lf 2023591) (lf 2023591)) (node (lf 16711950537) (lf 8190993956846249820172) (lf 16711950537) (lf 16711950537)) (node (lf 17114816731) (lf 8781442897289941483546) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843104910) (lf 1117019164512288870) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665309) (lf 16577708126) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862871) (lf 891789697402585100) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590849) (lf 9445723845626832846880) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1188963496369373188) (lf 3359031) (lf 8781650081564498575420) (lf 1188963496369373188)) (node (lf 26940786647049) (lf 1135030261064368224) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 1112519965682810988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 991273) (lf 891790796914212878) (lf 991273) (lf 991273))) (node (node (lf 792721505079378060) (lf 3309933) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 106114751783081) (lf 1035937876733116456) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107619411) (lf 8781388844198808289288) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 122058407919676) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521677) (lf 109964250382376) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 1112497968739041288) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 140746884644876) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768189) (lf 1062934181703188506) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521357631633) (lf 954848892573876252) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592287) (lf 738678303241830432) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051105) (lf 8781650055176219508748) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224555201) (lf 8117414159328276348964) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 1071946878650286116) (lf 548883)) (node (lf 8265006124671624773776) (lf 1035920282936459304) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862567457) (lf 1112518861339328548) (lf 70922862567457) (lf 70922862567457)) (node (lf 7181475939) (lf 6936669404126758780942) (lf 7181475939) (lf 7181475939))) (node (node (lf 7379454317793767399556) (lf 3260741) (lf 9445732872617296904260) (lf 7379454317793767399556)) (node (lf 1523874) (lf 837755296490553372) (lf 1523874) (lf 1523874)) (node (lf 13490512069) (lf 639585919246123016) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 90170288537626) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337380) (lf 7084387492795500675124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 9445615746041636225032) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 15972810832) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 1135014320964337722) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 1153019920293822476) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 6936714439023520940044) (lf 139103322218715) (lf 139103322218715)) (node (lf 70927023726687) (lf 7231916398394055458848) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 8117450194722365145136) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 109963243552820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728433) (lf 135802840023108) (lf 141300197728433) (lf 141300197728433)) (node (lf 134705543946405) (lf 6493992582353198022670) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9961448981879698046982) (lf 3260753) (lf 8781713137456840015942) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 1035937875927810076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738501) (lf 129751499767816) (lf 14832738501) (lf 14832738501)) (node (lf 909361) (lf 10738073632) (lf 909361) (lf 909361))) (node (node (lf 828750302635278472) (lf 125357412974692) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515699) (lf 9298276011418640646208) (lf 1515699) (lf 1515699)) (node (lf 15101255881) (lf 9445732839631948070920) (lf 15101255881) (lf 15101255881)) (node (lf 17249018101) (lf 6493992588950267789338) (lf 17249018101) (lf 17249018101))) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311901) (lf 12616958003) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 8117414146134136815628) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841401) (lf 8781532972581023940640) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 79187223900077411688054791) (lf 3309861) (lf 8781650074967428808752) (lf 79187223900077411688054791)) (node (lf 6912598055) (lf 138551888052348) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 122057803939920) (lf 1728707) (lf 1728707)) (node (lf 1108012517094375590) (lf 7231970431693979353102) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 88520417992845) (lf 3211615) (lf 9445795936206219739228) (lf 88520417992845)) (node (lf 131404458745999) (lf 1144024267119116318) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989263) (lf 8191075019440519381000) (lf 6375989263) (lf 6375989263)) (node (lf 1007699) (lf 107763951239216) (lf 1007699) (lf 1007699))) (node (node (lf 981871590655615122) (lf 1116999920441557020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 9298276029010826690656) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227720) (lf 84671790792716) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 8191237158922709663770) (lf 2072701) (lf 2072701))) (node (node (lf 18144022470681) (lf 1144050657881211000) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 15972810803) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612375) (lf 8781541968785162420236) (lf 140202699612375) (lf 140202699612375)) (node (lf 8658034785) (lf 8781713116566119088160) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 8117459212916736180292) (lf 92918464454791)) (node (lf 3288670217) (lf 1117019161089736806) (lf 3288670217) (lf 3288670217)) (node (lf 12027736550504854511682) (lf 6493884492663606050824) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 8781541969884674048014) (lf 1941613) (lf 1941613))) (node (node (lf 10109185075051814371347) (lf 3252619) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 864788446912512144) (lf 9298167911833444024360) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14698602707) (lf 792708306576998408) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 108864805060676) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638235) (lf 1135014319756378152) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 1112519958971924488) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 693631313797922828) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719085) (lf 8707854079378573721626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910161) (lf 1116978479159509020) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341883) (lf 1112492472791433248) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313297) (lf 9445804899425009385484) (lf 70925010313297) (lf 70925010313297)) (node (lf 9482770506747171569856) (lf 7305793448880598712356) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8781641061171104284708) (lf 1335429)) (node (lf 11208532131) (lf 95667175669804) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288176160) (lf 1112497971423395888) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1035953273856082082) (lf 8117261024846317568014) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155085) (lf 3211591) (lf 990900775847329862) (lf 1155085)) (node (lf 59926672416805) (lf 1008892084880769052) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514207752328) (lf 8781289765007005958152) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203773452463) (lf 108861986488346) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 107212853870620) (lf 1253401) (lf 1253401)) (node (lf 134702859460773) (lf 9298167918430513791028) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 9445624753240890982408) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 130856648556636) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165839) (lf 1035935129564659776) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311931) (lf 1112477078420455438) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 8191093036038052151308) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358985951) (lf 8191147090228696973344) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9463472261) (lf 3195163) (lf 891809488611885104) (lf 9463472261)) (node (lf 125906229436579) (lf 1135009370343440442) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 1112519962998456388) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099004218327990436) (lf 738668409583337486) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044522893318) (lf 3424597) (lf 1062970465587003472) (lf 81605370723245044522893318)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 14832738445) (lf 6493947543058389352456) (lf 14832738445) (lf 14832738445)) (node (lf 893009) (lf 140748226822176) (lf 893009) (lf 893009))) (node (node (lf 85231410240267290920763402) (lf 139651064135806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023609) (lf 1144031966519083094) (lf 2023609) (lf 2023609)) (node (lf 14430052505) (lf 78074720927756) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 8117306067439661121562) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076311) (lf 1144031966183538774) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570745373) (lf 655411) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186958) (lf 9445579719443640451084) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8658083961) (lf 990879885126402080) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 8191237177614407335996) (lf 13355786375)) (node (lf 11745419427) (lf 1135023663994601556) (lf 11745419427) (lf 11745419427)) (node (lf 1459212463387459588) (lf 135805658841168) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8121016421) (lf 8781496933888400261134) (lf 8121016421) (lf 8121016421))) (node (node (lf 97317584773263) (lf 3375457) (lf 9445804944504986124382) (lf 97317584773263)) (node (lf 3288719405) (lf 8264925063722461151272) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 6493992579054663139336) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 122057602613296) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 878300893987373086) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 1112467182413004808) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 103363488743436) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68726792364093) (lf 891797393983979546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53328528793625) (lf 711654512695427100) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671898730676) (lf 17181892736) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8265145767599913156766) (lf 1062926485121794060) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002361) (lf 7231916400593078714404) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92919001325701) (lf 3522875) (lf 9445624786226239815748) (lf 92919001325701)) (node (lf 101716705222821) (lf 8264843990133075312664) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217821735768159698950) (lf 8190984947447971807240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792429613) (lf 1152999578523009038) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 945853788618670227) (lf 3449251) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 864788446912512144) (lf 864790088797028396) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 129755526299716) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719730843) (lf 13423370284) (lf 121508719730843) (lf 121508719730843)) (node (lf 11585104751533025091634) (lf 16577036300) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 6051252709085342334988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 9445732849527552720922) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677893785) (lf 86871082631198) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 1112510064977739808) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695200) (lf 96766553096206) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 8707745998485074772004) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 8781713118765142343716) (lf 1597575)) (node (lf 1859747) (lf 13422952492) (lf 1859747) (lf 1859747)) (node (lf 106115691421857) (lf 1062946276330856496) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 6936696425724523053070) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997285959254020) (lf 3195211) (lf 1153030364848586822) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 7084360458003596869660) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328519692063621130) (lf 90169080578056) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 131407076245678) (lf 129752707727386) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10330428900450345598984) (lf 107214061830190) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098979476296319140) (lf 9298023806540972556346) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430036119) (lf 1071931485487497224) (lf 14430036119) (lf 14430036119)) (node (lf 1040503) (lf 140752387571806) (lf 1040503) (lf 1040503))) (node (node (lf 86441664369572614550798358) (lf 123158725681248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064438813) (lf 1112518859862933518) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 7305703363693911605260) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204578824383) (lf 8117414157129253093408) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 8781541988576371720240) (lf 13221601413)) (node (lf 810740302977712260) (lf 1116998270368809024) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 9445602264933595545760) (lf 1112510067527876678) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024071) (lf 9445471634152094990350) (lf 6913024071) (lf 6913024071))) (node (node (lf 113811198713999) (lf 3424599) (lf 1153043558988234832) (lf 113811198713999)) (node (lf 131404458762415) (lf 864777994169057310) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465223) (lf 8191047997842755108872) (lf 5436465223) (lf 5436465223)) (node (lf 7315529777) (lf 108862657576996) (lf 7315529777) (lf 7315529777))) (node (node (lf 102815008792731) (lf 878288799225069596) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 1144037464077221984) (lf 1564839) (lf 1564839)) (node (lf 15101239449) (lf 7231763265011608305676) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 792718202181648410) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 1144037463741677664) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714816837451367415836) (lf 14764703795) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658223678075989245982) (lf 8191237151226128269324) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 8658083905) (lf 1153009474127659040) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 8191345264005464424508) (lf 13355901063)) (node (lf 15503515783) (lf 1135024763506229334) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 1062970466325332060) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016361) (lf 8191237152325639897102) (lf 8121016361) (lf 8121016361))) (node (node (lf 97317584773257) (lf 3309929) (lf 97317584773257) (lf 97317584773257)) (node (lf 3288703017) (lf 9150449844055423057960) (lf 3288703017) (lf 3288703017)) (node (lf 1071978770998018190) (lf 738665111048454152) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023651) (lf 107764756545596) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025421) (lf 1135014319085289502) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526453) (lf 720650710592782344) (lf 12953526453) (lf 12953526453)) (node (lf 6241869907) (lf 120955675049996) (lf 6241869907) (lf 6241869907)) (node (lf 114852565098911132447113276) (lf 8781541976481743814682) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 53330676293657) (lf 810733704497758236) (lf 53330676293657) (lf 53330676293657)) (node (lf 1135012671898681500) (lf 792718204798894106) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9371950412022486253726) (lf 8707854071681992327180) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969537) (lf 8191147092427720228900) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 1071964470836330564) (lf 110511187435657)) (node (lf 828759099802173604) (lf 8264852999531353325596) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127008023060679) (lf 78074452492296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16913375460) (lf 9445723835731228196878) (lf 16913375460) (lf 16913375460))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 1135012667535654956) (lf 483379) (lf 483379)) (node (lf 1531287651155091524) (lf 8191201120230085984264) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8389566549) (lf 120959567364166) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730829) (lf 138551552344108) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528627387) (lf 1112492471449255948) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725987057749) (lf 7305631306099873546252) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 6936714450018637217824) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123708011454621) (lf 1134993977180651550) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 846766893926080548) (lf 12819325087) (lf 12819325087)) (node (lf 17248821471) (lf 9530114062) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 8117459195324550135844) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286727) (lf 3424519) (lf 990882084149657636) (lf 286727)) (node (lf 7084274890716363292816) (lf 109962438246440) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1581121) (lf 990882084149420068) (lf 1581121) (lf 1581121)) (node (lf 141302345474209) (lf 140747018862606) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7379454313395251101828) (lf 3178821) (lf 9445723865418042146884) (lf 7379454313395251101828)) (node (lf 12483674274) (lf 8486258964412544385052) (lf 12483674274) (lf 12483674274)) (node (lf 8486430125394151096454) (lf 6936615357632695353352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960551) (lf 9445795893325266255886) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 1144037459110920236) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 8191237149027105013768) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 14764703824) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873420) (lf 1116999922052169780) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16845889723) (lf 1112511163147206668) (lf 16845889723) (lf 16845889723)) (node (lf 12839366271999406669852) (lf 8781370831999322030092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9335178535360133824700) (lf 8707601881097975398432) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3391763) (lf 8707709976285125509168) (lf 1089541)) (node (lf 55528894308389) (lf 138548129792044) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 1071960072789655603) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081079493) (lf 8707583856803861233678) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 112160656171140) (lf 3178833) (lf 8707863110767084290118) (lf 112160656171140)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 9127460872) (lf 1794255) (lf 1794255)) (node (lf 7449976881) (lf 103364830920736) (lf 7449976881) (lf 7449976881))) (node (node (lf 10805780617) (lf 116561319952468) (lf 10805780617) (lf 10805780617)) (node (lf 417831) (lf 9150593972437638709312) (lf 417831) (lf 417831)) (node (lf 15101255893) (lf 9445723832432693313544) (lf 15101255893) (lf 15101255893)) (node (lf 2023655) (lf 7231844337501482516506) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326811) (lf 139651399532555) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311925) (lf 11006271524) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 8781442889593360089100) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881518900173848766) (lf 8117450185926272122912) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617319431) (lf 3326241) (lf 8707854091473201627184) (lf 2617319431)) (node (lf 1026919682362613892) (lf 125357748519012) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 581699) (lf 120952453726259) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 8191147080333092323342) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 927837191354318991) (lf 3277149) (lf 8781650099156684619868) (lf 927837191354318991)) (node (lf 16040583343) (lf 1144001175226777630) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 6936696422425988169736) (lf 7449731143) (lf 7449731143)) (node (lf 1007733) (lf 130852890460196) (lf 1007733) (lf 1007733))) (node (node (lf 120407194820755) (lf 963877533110681628) (lf 120407194820755) (lf 120407194820755)) (node (lf 2023575) (lf 1144040762612105318) (lf 2023575) (lf 2023575)) (node (lf 15101141145) (lf 8707502790911056789516) (lf 15101141145) (lf 15101141145)) (node (lf 17114816699) (lf 7231970438291049119770) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843072142) (lf 1135033563021803622) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 15838576691) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862863) (lf 8117459182130410602508) (lf 140202833862863) (lf 140202833862863)) (node (lf 8658067553) (lf 8707863089876363362336) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188972292462395396) (lf 3408183) (lf 8781713131959281877052) (lf 1188972292462395396)) (node (lf 3288670245) (lf 1144037460319125600) (lf 3288670245) (lf 3288670245)) (node (lf 8412670170696942895236) (lf 1153052355081388083) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843396968488) (lf 8117459183229922230286) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 792721505079378056) (lf 3285391) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318524493969) (lf 1117002670025932840) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150867) (lf 9445471630853560107016) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 129754989428796) (lf 2056371) (lf 2056371))) (node (node (lf 51131384602653) (lf 1026927928699289640) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 98415418146824) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 6051225687487578062860) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 1071941381092147226) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910173) (lf 1008892088102420508) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 1112479278651703328) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329681) (lf 9445732841830971326476) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303956119745) (lf 8191201135623248773156) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 1153011673150914596) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 1116985076229275688) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 1153011673151234084) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504023779) (lf 7231817309306648477710) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3293509) (lf 8781713136357328388164) (lf 106507)) (node (lf 12483674274) (lf 864776894657429532) (lf 12483674274) (lf 12483674274)) (node (lf 110514274869385) (lf 8117206978352254140424) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735087) (lf 96767358402586) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 11363716799950966136882) (lf 9297996781644673400884) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248672326) (lf 891787498379329544) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549845) (lf 17180917840) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 1144021520219095098) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 1153057303689166860) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977949) (lf 7231862344203410636812) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138711704186634747966) (lf 7305703374689027883040) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 8191237171017337569328) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 1135006071808557108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728417) (lf 1112510067393658948) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260036) (lf 6936714440123032567822) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9961593097067773902854) (lf 3293521) (lf 9445795924111591833670) (lf 9961593097067773902854)) (node (lf 11879702695) (lf 1117002669220626460) (lf 11879702695) (lf 11879702695)) (node (lf 15906480325) (lf 130851011411976) (lf 15906480325) (lf 15906480325)) (node (lf 8657952849) (lf 120957017227296) (lf 8657952849) (lf 8657952849))) (node (node (lf 1269787) (lf 126456924602470) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 9372062987713613070400) (lf 1564857) (lf 1564857)) (node (lf 16711950551) (lf 8781713103371979554824) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 6936714446720102334490) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606352326799) (lf 1008922877850550356) (lf 122606352326799) (lf 122606352326799)) (node (lf 33538661785629) (lf 16577429564) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 8191201122429109239820) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658083965) (lf 9445615759235775758368) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 8781713125362212110384) (lf 9597689991)) (node (lf 11342766243) (lf 139651399680126) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 135804584968272) (lf 1859779) (lf 1859779)) (node (lf 1108016365720617126) (lf 7305757407988951777294) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 97316511015053) (lf 3277151) (lf 9445804943405474496604) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 864783491727196200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 8707583853505326350344) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952629915) (lf 1135014318951071772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 9372063005305799114848) (lf 3825639465) (lf 3825639465)) (node (lf 1008923978503880856) (lf 87970325725196) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889492573) (lf 8707745992987516633114) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342749213) (lf 1144052856904466556) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472861) (lf 16577839214) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 9445624755439914237964) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658034753) (lf 9445795903220870905888) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 110510650499207) (lf 3359035) (lf 8191246189211708604484) (lf 110510650499207)) (node (lf 97318121824421) (lf 1135043455203901560) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027664488512300269574) (lf 7305541231908302716936) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389501029) (lf 9445624756539425865742) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961000) (lf 9298275998224501112872) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430134419) (lf 8117360100739585015816) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 13153992772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 107214463729708) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 1153019920025387016) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 8117261023746805940236) (lf 14967070875) (lf 14967070875)) (node (lf 141304224719069) (lf 8781641055673546145818) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863954577) (lf 1134992877669023772) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228243487) (lf 87966299349024) (lf 4228243487) (lf 4228243487)) (node (lf 53332555735073) (lf 84671925010446) (lf 53332555735073) (lf 53332555735073)) (node (lf 1157564759124213952) (lf 882795692287361060) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 9445723847825856102436) (lf 1597573)) (node (lf 1351843) (lf 98965710602284) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268019740704) (lf 96762392371248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 8191048001141289992206) (lf 1876069) (lf 1876069))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 999907975236288582) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 1035913683047645212) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 9445372551661757775880) (lf 745551) (lf 745551)) (node (lf 140203773255855) (lf 10335420442) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 31338296188937) (lf 107212988088350) (lf 31338296188937) (lf 31338296188937)) (node (lf 846777897163571364) (lf 9371954894725486215220) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134471) (lf 990866690986868744) (lf 14430134471) (lf 14430134471)) (node (lf 16443416757) (lf 140752253354076) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882915343) (lf 1116999922857476160) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 738668407637180430) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218709) (lf 8707601870102859120652) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358887647) (lf 8707655924293503942688) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074084997) (lf 3277083) (lf 8117459201921619902512) (lf 11074084997)) (node (lf 125906229469349) (lf 109964048859200) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197630113) (lf 1153057307447263300) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074083391570215076) (lf 8117306060842591354894) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 87420906365063) (lf 3490133) (lf 1071977664975962192) (lf 87420906365063)) (node (lf 97318524477583) (lf 9150620974244193681436) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 7231817306008113594376) (lf 15906480269) (lf 15906480269)) (node (lf 892977) (lf 96768029491236) (lf 892977) (lf 892977))) (node (node (lf 85232590831888008332066826) (lf 878287699444989976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 1026943873765376096) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 5903597691702104670220) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 8191093043734633545754) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1026943873429831776) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 1466448) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105784551419033653416149022) (lf 7305793435686459179020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808609) (lf 999887084515360800) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134610055) (lf 3506479) (lf 8781532987974186729532) (lf 10134610055)) (node (lf 15503515811) (lf 1008923973939626070) (lf 15503515811) (lf 15503515811)) (node (lf 1459221259480481796) (lf 140746078945331) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6913040425) (lf 7305793436785970806798) (lf 6913040425) (lf 6913040425))) (node (node (lf 88520417976457) (lf 3490145) (lf 9445804952201567518828) (lf 88520417976457)) (node (lf 3288719401) (lf 900818892795314216) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 6936714436824497684488) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 129754184122416) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 954870333990141982) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 9127223304) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 107761535320076) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658419772) (lf 8117459189826991996954) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293663) (lf 756690508969213980) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 720660606197432346) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194654) (lf 1071933684510752780) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002337) (lf 7305703376888051138596) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187370117) (lf 3195197) (lf 990899676335702084) (lf 110511187370117)) (node (lf 97318121808009) (lf 711652306961285144) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393167559) (lf 8707493781512778776584) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788191944845590572) (lf 8191345238716696985614) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 105564995911824) (lf 1135006070465789996) (lf 105564995911824) (lf 105564995911824)) (node (lf 51132995625029) (lf 7231970428395444469768) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 130855037943876) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638221) (lf 123158389325868) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 1112477078286237708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 6493974566855176880140) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 8781713113267584204826) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123705863938201) (lf 864777999537930270) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 1112518861070893088) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 103363622961166) (lf 15101321437) (lf 15101321437)) (node (lf 3195139) (lf 8781532974780047196196) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 9445795905419894161444) (lf 1335443)) (node (lf 1351717) (lf 116557896908844) (lf 1351717) (lf 1351717)) (node (lf 141300197744829) (lf 1112497972228702268) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930162274341) (lf 7231844330904412749838) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 85771571798148) (lf 3244363) (lf 8191345269503022563398) (lf 85771571798148)) (node (lf 59927477723173) (lf 8412526031313100505116) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695949) (lf 96766150443016) (lf 1695949) (lf 1695949)) (node (lf 139654017433774) (lf 130852219371546) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 88520954929289) (lf 107214464483380) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675319574692) (lf 1144024268998164538) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122609976631495) (lf 1152996279988125704) (lf 122609976631495) (lf 122609976631495)) (node (lf 974951) (lf 130857722298476) (lf 974951) (lf 974951))) (node (node (lf 86441664369572064459407374) (lf 125357748936804) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860077) (lf 1153057303823384590) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344076) (lf 792710505600253964) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140203773386943) (lf 8191201133424225517600) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 990888681219424304) (lf 13221798021)) (node (lf 1026919682362613922) (lf 1135012668878323776) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9445602264933595480224) (lf 1112511167039520838) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927751) (lf 7231916388498450808846) (lf 7449927751) (lf 7449927751))) (node (node (lf 113811198828687) (lf 3539287) (lf 1071986461069115472) (lf 113811198828687)) (node (lf 131403519221903) (lf 954849988058644510) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376005711) (lf 8707556831907562078216) (lf 6376005711) (lf 6376005711)) (node (lf 1056849) (lf 11006509092) (lf 1056849) (lf 1056849))) (node (node (lf 120407194837147) (lf 878297595318222876) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564823) (lf 1035953272043389028) (lf 1564823) (lf 1564823)) (node (lf 16711852233) (lf 7305550241306580729868) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 8117360110635189665818) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 1035953271707844708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187765) (lf 14765416540) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195735) (lf 8707745985290935238668) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023611969) (lf 8191345248612301635616) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 8707854098070271393852) (lf 13356032135)) (node (lf 1384489) (lf 1144031962760986710) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 1112519964609069148) (lf 125908377247941) (lf 125908377247941)) (node (lf 991333) (lf 8707745986390446866446) (lf 991333) (lf 991333))) (node (node (lf 6493974569610265067656) (lf 3391851) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362477613) (lf 9371810772940340330536) (lf 4362477613) (lf 4362477613)) (node (lf 184724396580942) (lf 8117306057544056471560) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 108864268189756) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069837) (lf 1144021518340046878) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 1112477078017802248) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 122055186694156) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792886373586534460) (lf 9445624763136495632410) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10625756950164884652056) (lf 837755302262030364) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 98416626106394) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8781641047976964751372) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 8707655926492527198244) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 1153029265336959044) (lf 110512261177481)) (node (lf 792726454291169416) (lf 6641584557038233780252) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127007083520135) (lf 5682236760618164142088) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906668748) (lf 8707863079980758712334) (lf 15906668748) (lf 15906668748))) (node (node (lf 5838725143) (lf 3375485) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 139651399532588) (lf 417827) (lf 417827)) (node (lf 14832804051) (lf 8781496930589865377800) (lf 14832804051) (lf 14832804051)) (node (lf 8389566517) (lf 122059079008326) (lf 8389566517) (lf 8389566517))) (node (node (lf 846764701413228684) (lf 109964250480692) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107355) (lf 1112497969007476748) (lf 12685107355) (lf 12685107355)) (node (lf 53332555767837) (lf 720652911562194956) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104127525053) (lf 7231862355198526914592) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 106113677861009) (lf 1144001176435408926) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325179) (lf 846775147242684452) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 120955809267726) (lf 15101321377) (lf 15101321377)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p39165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa492150e7860a439a3dbc99313361edc4cb48c7918e239c4464af195e2376c0b08d7095e305740b48f6a95df1d143d24833805220ca576caef15da1edc5785255858a0d22929c799059a1a7a1c5c30507fa0e2a928c2c921c9493e2f88588a49b0c141c5524b824e083a924c2170519491e6ad81691e0d48fe008923ea48b139c377524384da4422920c01b048148fe00d823c907f236441f523d82b235b291dc0310c321fea91cc8c3115101ae0c180a080d301ac0008068a46f10143d252358e321bba45ec8f5117948ce1b78348a463013c06580c4a45f0b2434f52018f2e4802916c6030b49211e43e8846a45710240f05229889200e42498464a137489c84d84cb212d489e26084bf215148960d391f2a44715bc0a75221843a0a3a8eac60123a9487e36a86e30f0d48763cb869e928724f40f68942a43700ec0535219889e1bba907c16b241e028243bc8fd10ed485e1b38438a42b178c2c4521386ca10ea908d1cd041d483e251814ca41b006c147520b84da31ba904c01302a1481e01d9205842e08f243cc8e710f1206e43e881aa407140c2d0484591ce2112461c8fd118548062fe85d8a3ff03248fec04f01d147ee2b187970bf217628fcc2c9229147de02780cb018547d602780d1018547ce2b7814ca3e300a404c51ef8e521c942ee51ed8946127c8f5c7290e4a174a8f4c2c104360a228f3c2170049479630c861d20391bae19c86eb0c9520ce04b8811102623ec47e8833101604dc0028066a3c705ec10851e181aa477e15f80c4a3bb14143978550a38f06bc8e351db8052019a8ecc37f029d20de4738836a3af14642e951d58f2e17623b8c03901111d963b287710ddd474e02a848f090d47463988554a39f085c12051cd884a10d41a451cb8942472618483070049471e16480c8a38b1cc43f951c38592031242cc8d110b147060d785d4a37f22c446484df092e161a8c8c031232146f625b80a6a37712cc25551b9835206b41a448e591a223922edc4b1014d175e2ed84a70bad219639283ff10c91e9639287a4a36f00e42498466a36b0db414151b386060d8418d51b180ca207640e88fb101146be6bb815f1f2546b6199832f03912296452849ca357222445451a98062469e04c84df234b206c43e88b0a3470fe421d51a180ce2036476880c91c723f44714f3f82ca3cfa1bbc2fd02620dda8cfc2fd06ed4676199832f037d242648589088e671c8c1b68732a33715840cb8136a33307e421f5197a31e02628cac81f111323f44445193a1e220428c8c09708aa463e40d887d1121463644b88ed1041462e46588fb114d4626031811c9107220c442890690bf23d442f486f921621ba8c3c15f1d254616129864ca30703fc2718512a2cb459418751818e461cca8bfc12701094576391915ca2fb14642ea517b89fe1bba8bbc72306da457245cc4030d39218e8bb88b890032004431430f85f60c3a3d0c7250e7e1e82459c901116545e618183cd06ba1c4418d51618e4e45828bbc90b11dd45d62bf81311d3123ce47a88f2a2e71c343c148f78ffe23da18fc303063d0716181835d063507060e0833f038945c640988fd108545be748815f1dc545b63888782a2d72004441515fa2be0472416c8f5105945a6391870722c20cc439951678e461c2c1b18732a2cb04648b1c85d10554586307864c90bb240442e48658e8e1e92402c80510ca0caa46dc90b11b543f608c832b21fa20a28afc82d11ea22028aec7050e65456e0b28e8aa2b31b9c1a451578e7e1bba8aac7150639454e39284030f4a1e9c37382b9069145460938088905f057c0ab8eae8fff1ffc417514f860a1c943a386ee86330c0c18c431d86060c721f4c3e90e760dd617e8374a29b242c45c514b8e7e1e8a8a4c21705111e262b4814c862f0c0c18b47858f121b4c3c251478e1a1e1c56fc6e30c6118e638787868c671c9c12b86130c95110e31986d50c7110fe221832f087d2b7656f8adb0f6e2b728a2c32f067a0a028a1c179228300f4050513f8e2618ba89ec7df07f21e9289dc36b050544e621984230691237628c84848ffb1ff446e5137896e44d601d80a2911723b4445513386ca0a0c898c33d0875438601e90e0855b0ab4195885311ea21a2243c44b090d44be01e84b1014523a61b2836b041d21564748854850b094c327427f84fe0cc4142512d84b6183c325512b818603140438085021e10041b590e8a2530ad434e5127888a186401684568ff7026440a87fb1116115a892c8172247239c4635121888a187c0198456a23f186c135822aa23b00ac1358066a23708743775119911e2136468884ca22f15ac3775115855202c2889c56f0955444612f884b805e212c04c510f8eaa19da04cc08f01314436019910b84ca442602480668163024405851078066099c30e822aa20b0acc062510386ce1102449c8fb1125440642488fd101543fe195885b21fb242c43250fb84ee021a87cc04b016143ae202873f21d543de40890f591f62072879c11f069143c647d8832a1df20d447e881e909708ac40a88ed1095235e46c88d6a1db138c28850eb8e4a172c3eb87a4a1d31c9c1298348a1cf0ffc3a3838aa1cb136c06450e3846608e401250e18962119220bc3e503ae105a86fc7250d2a096c32850dd84a6192a5a5c71f0e422d2a86dc05d091543661a6838f0821) (ReplayFast.packedGroup 6 0x4b8a998c8fd01054cbe3b686eea65b12bc247862b24c54cae06e8039024e4b8a994c2bd0d3d4c9e3c99304a64b15b43109304a64718243f95321807e18ac234531f8fe61fc439f87a8a63b03140f280c8a6370ffc3a387a8a6330124913c4c7244d4c5e9868456a62b183c32553138faa1e0a988c49f0cfd4c3e06180570691445610e828c906f133c88a449d906e1272986c6170cfd4c2e0938082a61300fc315821725d20914120930786be0c6a982c5010a0e1bba09dc55f027545f601b80dd04ee0bc493a82f7057243cc8be53038ab6161a879c12521e54c0692686d30dc61d0c97fc6350d054bf640d80968157023c153828b05120dcc10980ab1022025a055d0f10fea02ac09a52f38c3a4bca97dc893110d4be628e8112a5ef187422b52f5844a115a979c4570c7e221c4498470a5e31d0c2108437249a05bc3c152ef8c5619fa976c039091e0154971846508c6021c31090dd0a561222975c3fb2499446e0a185710ae6446c14652e9895e189c341870f08d1047e21b860105e60bdc15888fd023e06ac95752e7912a204c04b52e58e1e1e0a971c48f00aa0212970c7970ba54b7e3a4838aa5bb0d2496dc109021a009296cd0f5015d4b5e41b8823015d4b56389850aa5a7036c9338015013d4b4600c8084a227135c88952cf854e02c2966c7130c614b2e2498462a59313d423452c780aa0092962c52b09094b0e28c8482a583185c11552bfa532115a95ec12701154aee01d809ea573036c89752b7a4e2020a8a0c4b122814ad621b820ca22b010c88a52b380864ab2958c2b50d3d4abe21b80dd041d4ab63308066a55717fc2ea52a985620d2223ac63b0a1a11d2953c55b11494a961539148a547157c09c52a1886e0bd2487c875121d126e24d8588a4fb005414446258c4a18b437748cb8ade232a93dc7070c1e18c2929c7970fdd492e08f88fca45f43c42af922f026d48ee27a8586a45f003441352278c7e11c28fdc03704ee020a8f3c0dd24954756210927ca33700a404b5191855e0d228c1c043015d45f693e8082a257134c24250ed81aa0afc26d80c6a1b3010c058509b89aa016c064490b832e22d4480c005015d23f6139827b069123ee021881121ea02c2476c4d111d923d602a844b23cd23b62b1917c91d7013c89548df811e46423fdc0310ff52376222923a91b3111493d48d189b6494a465c4d723a922de3909182916b024c8cd479189a22372321c71f0c851156222845488b3111422c4453888a114a22bc44508ad143e390850e8a231c84288472b8e4243b238dc71b0e55144e39085128e3b1c743c8478f8e3a1e3a23ac44708e90de617e8378826b024c09a413b812604ea09cc093027111b6223846c88e7111c2394471888e11c209bc093026d02ce04880b2861b0bec186431185f60c42056c091015902d604880b4815f0244057446f888e11ba451c3e121b1025e04780968137023c04d409d811e027244fc89f2135228626d922e913f12f4913488589ae47ea43ac88510e920c64428830900f23d440347f791ea1fda43ec8f5116920e643e8838904b21f4412486991fa21a2007c8fd001d212647e8848913b236445b466b920219aa076c90101d921c64808870809b242c026487b91a221ea3fcc8ed0ff1225e4768896904f23ec41347f591f61fd244dc8fb11951b3e47586ce8cd7237c335449d91421272435c89f093921a644e849c90cf228c24e482791361272195c86b0655201e434832a9007219c19540ed904e03b2026c80300991fde403804c801f1fdc00747f98ff2003a3fac7f5001d43e6264809121f1498e01c8464a36f11248db51858e4e46128a5c725229544f6392913ca25b1c9c89642858e4e0a12245c44b0915120e2258482a1b7112c86d47a98e4a1ea23d1c7250f4513ce22684f288c7112423147a78e4a1e9a07ac30901e90c6e181831a8c9b1c9c32646518e4e1942324c7270c91437639390dc8c971c9c325464f8e4e193a244c44b0911121622584848c2b113c30a446188921182234c44908d1119e224846688cb112423245258e521492284c4490a111bae26d92628dc31b843754b4b8e362d2a870c44921c14a7e27a85a0a53b0354473c05b09aa4412467c8e7119d4a6e2488084a53322244055297847a1c540e24509807e12b4284862d08d14a563029202a527134c255523d8ace48f28f3c03723cd4a4613d8273034a4a3e0d08348a40712b4901528d8c220092945c4d122f94a2624f84a70b414a1e25692858892140c23451c1856645222fdc4d90ac617ec8e0528389b60afc34e51df89b6477a940c039095a1124281849308c549fe06d84b5014949f62189270a4f700c4150861f0ff549e63a1828ca4ef062c104527180a249c293ac421057a0bd2939c0db096a05e4052526d81ae49b2938c0530691450e25680db228549be26b85630bf61752936c4b502f249ae01a80a0901f21f4407408d82de1e22045c08b00220232934c449095a140c01f8462a4cf0ad414452658eaa1622123c04923b508fe1238015047d498e02c82cb018906ce0d98348a47b159437750bb804212aa84dd09b098a131c85d4f299e52058c91e4f299afe0574794486d8656221443652618d6e430292fd0e7245d20d647e8834a4bb202c409c8fd1025308e6118c250691496e22684aaa4b3112401f8464a4af)) (q (ReplayFast.packedGroup 6 0x111ca09445d9dc212545ff85db007a44bc06d80cf009212f435590671fd6499c15a801f04360874145864d0d6a1174717802b276e203434e88ab09ae137ca2985e920b938be7178fe528a61a7445384d721ea4ef47f3445d897a3e847ce8f7d25d219fc015869b0d3a11749db878b229e129c26b880909e63e7c44d850d0bc2156c2da4feb897a3fac8308fa30056514ca2893b6a0cf085c98492670d561ad483345db807a176c770928702e61aac7749267056a086c14591611b63439c34d4bffa8be3b845ff90691d72012425e93b70d5620244068893115611c426f863b1b6236b46d985e1056a1a7426b8dae9b6312f402493b71012224c238863b21ea51140aa8db1056a499c34e869b0516007c25384db21ce05340c580af1bed41a610b92671b631aac7744c018566136c8f090ed0956006c0d1948497ff125477086b5290636c45ff8503009212f49db86ab0d7e20244068893115611c426f863b0bbe480c2d484a7225241a48334bff88923fa45ff8c010d563fac15a867f24ce0a2c340934704361dcc26b91611b6b219434d4db182aa3b84a228db10d7e4dc46da54839dc200fc10b850929024a1c3158db129060554a225485a5be0a3aa41c5030b4e480c30192790f01520610b85690ace452414682b12499511e0b2944728a551fe20287a8a89b180ca26547d8e9a1a02834c77320d151ee06a81af041d51e60b785690b4151de2fc92e0a8eb05542c45473a8e24694a295471805251be0b28096a8db514426f546b82f24e8a094c12902420d22970c4d725c151a696c8808a8cf1fe440a546589b206bc0615463834e0832a30c18b1109517e0148d54a8bb10dc17b545ba5b2229aa2cc8251161515e45390f5230551560c680aea8a717bc26f5413a44e19a4a095451901e22c2401c79709ae158c2e940ed801e03b4401544f8f2e175aa1dd43b08e1511625e9444a89b1dcc2cf544190322044426889308e2196c329822aa6f712f4014937b2881512e44b88aaa8930afc26d86eb26ce19faa23d1a5012d5106024880b112a5102a22c049012e510e408881511262034a20c4710cb6091aa1fc55f10d150f60d790eca877195c88454398bf21692a1bc4cd032a02ca88cd11908ad50d687a9414a867006404454318ade071aa17c0d9257550b601684c92306465422b542b88ae223c448884d101e08ac0038066a8531d0c9265101a20208aaa13c4b70145509688c822aa83b033ca0e542384be0bc2a10c80f00cd507e97d8456a83b0acc062801b0511506e30786eea83315b425554178ada15ac9fe486791ca219aa0ac04b099202baa09c89710d5504628e8484a81f16dc286848491d7135402a848711d61212a06c055089612443c8540b806a4fb2463c8c72605502615490f91042225c9135407816a0a9c14554058a32192c24554038e8e0ffc3d154018c96120a9e2c1950bca4f129ffc5730ae24ff631086270ddd4fee4048893244d4fe698193bd104a23229fbc18d23054fd60b980a6a7e7140c2468462a7e312c490d53ef807a12c49f6c0d901454fae2ac8586a7d3185c42553e78526025c40c884d220d44160279104a7af00e422484af24c6118c31093d726094f96095812306914f8e3868630a7c3158c8dd53df8996209a9eec2cb059a0d2292ac5f70b410b061609254a7b706ec0de8348a7b300dc02780d321f54c0e2f29302a7af15cc255510581a644129eac80b1026466a9e9c51f09e54f4611a802480d309ac03453cf865e070a9e6c18f2797158409b52ef8c06167a02bc05700b20d2245dc4af25dd22ce01f84a30ae615c43128468836706dc0d9486d89c6144427d88b31175157643688bf0a221cac2ae8586a793157c0c692d7026d045e08b886d117d215642a82aaa527112c94953c7832a077a9e2d3bd03be4f0e4228822a78300dc042808904ee03929dfc05f06914ef62668195015d4eee28a84f2a773012c264818d02ae43de05790f7012d4ede1359108a76b010c03253b3806218649d8d37f012d4ebe26b869ca75b0a24146825107f60b3a9d5c03d0bb54ea61448015014d4e9e01a80d701414e9625b921aa74712dc9d0c0db01494e7e1498098a73b087430a539ba6fa43e29ccc2af05114e5e266819701654e561188024a7271d0c1c55391835e13648fa538f81a2136c37591b923e94e36068938b809e4e2626d91c2a70f181c2d251e189b64782263c4c70c7e11b29c2c03127070a4c9c0c61d01324dfe8c78456a6fb207c9bdc81301314de6259867ea6ef1c5c18c5375843a18d29b9c23d048218a418d53718ee61a029b7c471054e18ec34e536d8c2e115a9b5c86911994da622484af09554bce26392f2a6cf458434e53658a2e13ca9b1c4cd21b14d8612f8066a4b312bc92c5339899a4ce29afc01f04814d76267935ba54a02c292cc62b24b14d6687a9357a54a43e29aac471231a43e29a9d1f124ba476a9a8c2a705114d3e003884aa69b04a4108534b805209ac97b929923b54d0625986290c464d029a4c1a301914d1e25786210c4e48f425553458ae21bba9a1c4b30cf6496e3bc8767247a496c3775341a47a16942d0876722f54cfe149933da676495a886c293221a4cee92e91f0a673065c0575337807e18ac9435335896e00d406b80a2a3ef136c8fb532588ca118c99284aaa667204c04e52e38072) (q (ReplayFast.packedGroup 6 0x2b9471886191c752b9630e861b1cbd2a3e25a817d014d2a2e10a84a9006e014c012486d87520ebc1ce8b0c873321b41c98a8b071e2a3a1c9c86d07260e6457a4a8d968a2b9c32c8ae492a7010ca34806690db2a3457983a515f114267f48da48243048457e8af7071e2bea090c12115f20e6c57a4121872a0e9c57940f98b5e21b2055c0f90eee1dbc4a981210b2a02ac2b385690ac6544c284931d2a3a0d1c1a081c9041a049c07149538ad2129c15a89532a314c76a7282888a131dbc3bb85670ad2523ca7d9520824349b407c876f0eee164498e92210a1215942b385690ac6129c090924d21ce0cfc1a082c70d4248f43228525092a1532090c0f90ede488428480ab2a320b0c9ce87270d2a04843f8539d81f21dbc2ca84a324361dcc98e922129f648f4221939c81f3142407c925f885e1fca07cc4a30d0203e2090c121239903e628485690ace03e4a93828b058602ac3f9925f263a488409381210a8244ec8e686dd227e2d0298ec503263a497a9cbd0e70d410416082810100494c76910876f0ee6164c2b285670ad2128c253931d08d24e5ca7d8624a63b1dbc2b38569094e005498e872729ca254ca6e54e5858e493414653978c620874307931d8d32439c146525f8a1202ac2d181f50fe548861828307051946c622b91ab09bd43be0168064958b00c404c4abf898602c253bc043236202c2284c7230e5a02ac1b78569094e04842a18509247a164c485922112a7439c34f490b85860b1c1a4459382f61ddc2d145098e5a1c8ca8e8305051902ae05586b7158a5394055d31d0e5a02aa19dd0f121ea133448540ab81564c742b48567067605ec2ca85930e3203e43f9843524920c5a055c569094e0cec0bd817924be165498e87072a4e2b149cb859302aa072c3d580aa81f3439ca4787ec815715a42b18df51daa3a3c6a98ecb1dae1c1c30b80ab054614243fd8ecc8157065c76b8eb71fa643bc0178a7712a62afc07c80aaaa4f10dc3f94ac589460cec2ca8680957f2b1455f8a7729070d6ca41539783ce1fca98ec33b0b26549498e53338c2e4ec2877d39721de207c0019332aa4b1ca43918550aa474a64884531da63a5486a8e828ca76300c49d8551f82160092a8ec307043a48f2a8cd51929b94c762b48567067605ec2ca90e7291e1fba92fc2c9263a006c92f828e8677544c19d551b8c8a122aa8cc4a70e4e1c943505513859215942b484a705120a2c00d8307043a031487281ed25be1ddc1ee85a30e2e48f48a787230fd9409e38b831c9fa70a8c1508fd29fd33fa4813829d1fbd3fa614b82931fd154461488d96aa1f48f43b785050b4502b602180aca9af1004a6ac3fd051d46b6282923c8677158c2b494d50676168c3bb876f25be46b4a6b48d5921223528d6c3410802537219dd4d50ad2158c282833b03920d0420083fd29b90ceea6a85052a1e08442c885630ad246b4254833b068e0434084923d043a0094a899511006e545e93380e2aa2346b4a885515898602caa89c4a32436544618e828d07ba4b7aa87c50529aa159c2b48563085e1094a4794d783920cec1a394d6aa1b1b0c69d550b8096132405a50db8c8a436aa84ca070cc2291a59bcb370cc22b82a74c4a30cf55356a6a84a30d0253a2a83c6ff07660c3c3af95059002241aa81c86f11fd2d16332865b168954063618d52a9ff124424354fd8062465c22a54fb894e53e639387250d3153de01594f58086019aa79c4a3014e53c600a828ca9df017424347fb888a1feaa76c4a9067601848e454eba32a43e2a74c20b086e539ea708ed729cb1b0c78554e3a1ea43e2a70c6b50d6e3b42a6fc6b51dc143be9cb88b5a1de22d2a6ec28f24420c1c91e54d5841615a42b3842f291e129c2c8876f0fc61f6434c94d50aa1536e93880889683536c33086651681536e573865f15c5536600980110225535639385650ac6535419d94d7a22a48f2a6ac52508fa155a96cc04325b22042a69c18b0ba9534602d8790a99f10bc10554cd920204daa65c15f0abe04daa64c18b041d531e01a80d7010953168928586a9870a3414483fb05860d222d4c437024e16a2a60c529090952fe02584708b53037410845a38b46128c2d454b1902643d4a588096a97b00c4a3753ed806a4fb2a5dc78d0b7552e600980a0a96f0dac140446f809611baa5ac56f034e1752475c039091e23aaa59d0f3266149de2ef9276a3eb136c8fa533181ba4cc2a58c001015d52be25194ad86fe0544a55c01f051952a6024846ea94f057ca52c031012d528e0428087020623f2a50c37f02a14fb625b93eca463136c918549f8922022429b8484a93b096c325549b84a209f2a4cc0fd06a20464414882b229a217428886cb061d095601291c904aa0d22a4bc74109555256008801b0489524e16681ad018d524625a81790b41523e1f9924ca91b07f41e5843ca917016c26a80c4a9131bf41aa9487874e0c3aa42c055090a14c404254838dee046447b871aa8bf1c443a1924d065e0fec8a4831888270f94209541387a246ca1c5c13d07152cfe59f8ae715ca19545714b3fa826198c32e8b3ea8272d1432b8b40a68f1cfc3d252878022121a90ac55b242941a62b1906789ae12aa22ec45d1941417691e87670b3d3fae01782a101313e7e000809688bb117476f4e2f8d56416a5ffc61b1095117622e8eca8bb7) (ReplayFast.packedGroup 6 0x464c09d400fac9e594c018844501220c0417f8bb52cae534c2bf8b4511525944007565781220c0417f88870fea59460259650acab0ad4abd565380621114048830105fe594c3fa8887114e534c2bf8b451769593e22280912c9e519cb29c04316ad593eb27965189222eca09dc30105fa04eab27c4450122012ca33c30105fe00c4a3394a4917322e434c55db806e576ab26c60f21b9592e153957a98cf1afc633564985fe0bec017822eac8f12ccae5529fa9a64a7ca5248df888a237ab22c48f24c5590e01f93f2ac830bf417d81690eaa0ef21dbc2fd05f6058c1db563f8a561dc2b1ec56727f90ede20483b6a1df0124877563b897a557ab1cc56902ea169a925d639010a492c043563980a6014487988fd011558d60d39634ac6f0dec1588286ac6b15bc0b6814cac670dec14554098096502287dc03721f558c68a4962f87f64922b16d3e5011145fe02780d122fd58ae3618ee0ac5313442555627806a036404f5625829a129c0615623854e4362b10c4b30b41587e2c684aaac3b12fc2f084deac0712fcb01561b80864ef2b0cc55b0b1148662269218ac2f0a6c46e561584da50848935613819e477ab08d36f1011583e02d954ea8470a9ca11560d8b961e92b05c56902de4a52a95c587097e448ca955609899a503a990c4af2641581e01c848f08c54fce25693f2a8af130ca2b9452ac0b221c44890f5101e02c416b8066a5bf052496f5425a84a115ab01c5e909bd580601e85032a81567e0ca84cd0bca156cacf55ff8a32153aafec4c328a557ee26680aea843508444853df8ab64f7aafcc04f01a6477aafbc1eb2a31243e26884d70c911cf61f6873d06ea243c3c755f581b644da318c635095e18c2af9c51b0ba9117e22f862f0966142aaf8c7a710ca0fe41ec55ef8d2e12aaaf6c2b5229157ae39d8758abd31bec39d866f0ead579e2bf952cabcb1c5c8d9515f81f60d548af8412abc7213440c8098abc31bfc18755df8df20c32aeec35d0e220c62aa2c6f92a89576e13b8240abb3100c3d355d789864b6696c919aabab24243c755d38eee16929eac02900864f5403355d186c60c6a9b7c4c926dd573e04e83bd10f321e440b55cd8eea1a02ae5c77f0d0157264958024a3470da43ee91a2a41f068c0b5920f0142006424f80c2ab8f1c1c399559fab3e16daae2c5ff041d570e0b2809aa4630b249184135831a055c059881f102620d404b80030269570601b831304f208f2a7fc05529fd56fe0be921aab7b00bc9cf54a18ad25282adac76f2b6956ee3be86eea3b315a40ba91d8ab731474323834895f7133457d55b78dde113c83455b58ec61bbaad9c361062d4b0e26892c2aa6f1464a9b55b181ba4af2ad7c385050d56b60259226a47348e42c45533a1b2092c02180af0052019407d83ef2a6556ae15f948aa9a3112ca6855a98e1646caa34d46900c949060089240ab4f006c3198486a76f00ac9db55a5806e473aad1c055090d56863078648ab3f234c41280aeab3b0a1c00f8150ab37157c0c68138855b0f8c15653fb80924fec8845599809e09ec13991b90181478e21591e2ab2f03bc0d0814cab2b05dc04f559382ce48aaac8c56f2403135c900558f84e2085411e558da24a026aac5c27701ba0bdaac4c6290c461bbaac3c4a30cfd561601c8466ab0706544a9558189b6016c3228486aaff00b445488a711562224449880d2876115aabed13703f64e92abdc37f051555e6264846eaaef12cc834957595de12aa9b7c04b21ea224c9b780b0a83b033c159941d24fa028aa0ec49f283955ce120823f04320c543775571a25e12dc0519301802a0a2414682b1260155be25b80a4aadb157c0ad8136a59700d425892caaad7059c2f2855b24c955a60b1809caacf00b422a54d380621152a07c55b113643d42f293bd032a0104a07446f912643d4025846f015e1434a69556580864d2aab1c2172ac30dfc146555f809211c2127c24f1e194a7e0aa929eaabb04a4107555ba25a118297ec58925fa2322aa9c56f0a3e03cc279554f889612343c8554ba326025a127c4c31c0a12f478184bf2a9612ecaa98d632a9e1b0c76c86b50d7e3c7c791824f23823b1a127c05b053a3ba4216877505660bbc33e8289049e1844a0255598eea19f2aa9c4bd1e06130c702805b097e552c25d9553018a1464245912d0d6a3c7caabc4b70cfd554e2618e05019e5542aa7d5532a9e32baa62d4c50135554e25e8f030986381402d844b097e552c0148099102a222c3c8848d1dee4bdcaa98ec6aaab158ca26c4b32899554e70286c323823b62aa8c6c31db1553e25e8f03097e5034aa5554d8d6a1a8c786554b9e12130478d554986a20462aa3c0ff0e5513f62be86fd09f955161a9871aaa87007c07794d7038d4efe02e93beaa8312c4231553f86860a0aa9ec07b2a770dac096553986762042a9bc56309a2174a909c2eb242554d602184c31022205487a880d016202bc03390ef01f60fbc125953386b243f2a98c15d067554be02184c328db51b40324b258cbe2c92a96c4e309f554ae45684deaa531afc770552782ae5292579c77915e61afc785552180b61354242551986ce10f2a89c48d08c153960c590e4a9bb00cc97b539d872228aa98ec4c908dd2d1626184de95f7065c8c14af9853a0272579c7790ede3c82080c10101e92b9e37b871a95cb)))) (q (q (ReplayFast.packedGroup 6 0x332a2e8c5cb0ba21542608c5e10bda3f2a603c72709152ff60b2930297e712cc33d4bef893e1a025f5c0492afd2fa626c82bf24392f965d3960297af09d45f14bd18abe156c7b14bc78ac2063c09c4bbd85660a2a5d6c589092e137a5d4c2b32af521e6184830502a10e2e7c1815f1e490ca62f485f321910c9e3628eea864b062c3c585ba801f003cafb41df842e1fda0cfc2790105046e01893e6801f2ed4007811b0c2e0e2c0ef8ba882771c548d9400f801e2ed2026c5732689003e36196470716003c192813a801f046c1c58031001e067c30b838b009a077e623803108ae224440d80990d620a5c61391f917f9013630b8c1117d2058c9d8400fac8e046c1c5887903be0ca40ef8617001e00c4026937f064d21e608d887917ae2f1c99948798236185c1c580311752311c9bf9563180e52f45f247f7851a4bac14443b7848a517c341419f982e3b840cf8bee8653305c7708bef297a21e41db43278062026404b94bd076a2faa192c16d0346594a09dcbdb0276306a190c4b32325046e1c5867d0e9a046c9bc8bbd17522eb417e82fb00620c82026c2fd05f600c40ef804d17d22fac190c29702d2573a0efc0311842306c5f9819f852e0edc43c809882372ed433e877507162ea43628bd0809b52f40b285ef009a205ca399123092e1622026c13b06520c841938325088a023ca5e81650bde205c4099467108a448c45485892bba156c3fb804d107a20a40cf811b03bd0e2e1c595f6a233145c3774c6789b206bc0634c57802e008c11e4c5389b203225f1c313047d2f6638a831897431b4c3718634972f46e4987410d857e136c94191df0d3e0bc417980c7021a10141b290e896bb22acb0e4b578e52043c1a44aa187aa04f41ee43bd8eea4d1a1c5c2b30512086c8e083bd07162a7e17882f314ff0d94140438b96ae470406a838b17d62e845f2438b96ae0acc144821d00360a2c8e082fb08a22d741778a9f0c6a1b4c38687070e2a1a0424f84b301922f8c1c58aa10cca29fa54fc2fb0cfe19f424f84b30e864d740648be307162a7c3308a7e96bb2d5c15982890436087400d828b23820ef4228828106be0db45ae86170c6a1c3434084b317c64ec25aec2fb0cfe19f424f84b30e8603245f1838b18a52d5e159828900362d745ab80c496bb47041de803101aa2f645ae8be504d618745cb4bd981aa0accabd828904360a2c8e08bd905de0f0c33e86810c2e12cc5e393b097b30ef412f828106be0db462b861717b1315e17d867f0cfa12cc1e48bc718a72a7c32f8aa097c7058c0b28c2097b32f8c5f28bd902ae4ec25f1c031172d2f5e5eb813b17e52f1e0b2815717c52e5e17f82fb172d2e6e89c82ee97330a349249374972f44641164b918e1a18d25abc49f2be10ef60078b912bf20ef425986810ee62d5c35586a918ad2d5e6338c52877b2e6c5e3800f2bc62e640078169077a2e5c5ab93332bb5578e5cd8bc72bc657e433f86172cb2309c0b493b0978f578c5e395f6ac83115c8d5d1ab2c3957de0078b90978f034caf84b9b801e2e6cafc8bc6abe30acc340828b07860bca5abc169001e0ef410b8b96877b00c404b881910f60bf417d829d16ae0ef430b95e78e9a19f2af1c00f093e44145c8524b81ba492aa12c033284956660689598a793056c9e4522f812648baaefc7a12be1560e38195e6a2bf074c8af5571a26e55c2aa1c4cd2b0521b6aa181c0872721b41c955dd897a514aa4fc055293d51160149444a90b1244a4252f380664bca978c42b25e150162689404ab7f0a8cb20559b82b6566aab4c0292ad13f4e14d8fd2a9db0ce4a7640ab8c0e02aaa46c35d2919526e1b6949aab1f0fdcafb435386a6577aaa0c0372b1d483e066920eaa37036caca54bf899252faa49c4d32a35436e26990da8b27181c2c9545f878e517aa09c4db29254eee2b593ba9197069c465539f896a56fa9aec3cd2bb94d5e01e9540a04f0d84813517d8e22504a623c031273d2f1e5e686ab188d2f0e06e8bb388560bda5d3d1ab08ad2e8e19a9372974318745abc031053a592404c4b5389a2112c9f047f98c0a1682007c00f176908be1fa82ce801f08bc5d1800f177a4d745ab87f917662f1c5a988a92c0650345e14b53896600c44098889294a11540b1815709ea2eb45d082f98efe58e2117d35d16ae08bc5d38b5305f22ed49ab8ba922fa593a9abc6c31769464e3bf86828ff300c4222809106020bfc02587f9104208bc9ab8ba6978f2f1c35a8bb4845f00c41178bc70c3e0a84af19192845f00c4b2d8bad053a578c117565b801e591c5de539fa73e0a4cb24c819109a5922b2cc6ab17694d769ae9565174d4d76b2c8ba9088a00c4048830105fe010c3fc882126ba57b45e6535d80864d72b2cc4450062024418082ff00861fd440887f910424e7c5d39149054e43642618bb4acaf156c2db46918d2216eab29c37f2956052ab27c6ab1799462e8c585baa977178ca5d5193854259221dbc297076d08be01882ff05f6187414e822e8f231c54317400f82762e845da91932c9e00c40078bb3089601543c88bc32c3a22a44098889294a115c0b4861d175a558c5d3565188961e428c9c4c300621114048830105fe012c3fa9467110e229c8c98454ac9f2ed45ab84c300621114048830105fe010c3fa9467110e229cab391938afe137a09dc15f294e) (q (ReplayFast.packedGroup 6 0x236646e88d929bd5a5631d9694ac6f0fe434f5467a8ce3b82a1cc2b92e714ece3cb842d2dc1236646e88d90cda1144a1c963727655c8e181830704795bce26c81b9018558de0698100a87358dca1c93b2ac6f519435a8eaca7670a84b9193b32da65cdc75f410184ee00dcb8282172c6e570411e8303062a18bc36e86e9089e4adc93880252ac60402a1cd73f11b200c4af697050c2e115c9d8888702ae059487a94392de63a5cb9e8f06a87300c49d8816502ae05545f286b90d4a3c8c74f8f1b1e2a1ddca579438ae7f57b46fe86a51c095cf614391d92e77062c15380b2ae730af41a4573785425cdc0aa81571d1a15a41bf8151003e499c3528ec6ae6f19c49d85735abfa5cce8d294bcae63097c17b54a182ea5282b97d0f90d1a52fab96c16519515b4e0b28ec0ad770c0cb5d48d98d6a329c8938891101e221c87a86b5006223649d988dd05463b84b9681571d7e5b4c74b82b3050d5b4e6fe8e97276a0a1c0e696d2ae5b5194756572b8d563342b94c5fd25c15c9e3cb92b0ae4b026440988a9102243d426196f9230607545a2572391b25194751572182ea4d7c3c4571f8566426ab8ec42d05dd5c6626188a9114e22ac40990f5101a466c8c181cd27695b262b785fd251551ee081812c94ef133c53b5465ad920354a32971b2d9251ecafc86b30d463c8aa3dd6c928f6035415f971b2e0f1ad4b83547b8d6651ec35196c901aa5194a4597192e3710dc17957199a66430c9bd90b0ae2f224ca54547b85421a8ca3d91c12d9151ee35a900c8bb7132c2ed546585665b22633c2b305e52e5e06a8c67057617fc0d788bf28ca016426c8129172e10c4a3d5715a53a428ab89c2b505dd5c4600d801501095c3e02a8488ae1b037487d570b878e0a32b82c2772b49537e15194dead935b24af6954ca3c7181409380dd23c55b26b64970511b95c26b7e8eeaae0f1acc78757058d6a0a84359900ea8d3010ca3457038e4a1a6a2c2c55b0b095bceaf696f2ae031814b5e56ff86060c141e956fd82d23c5ab7dd2fb297d5be68f8925d27695bde02a90faa57b037413b92bcaddf1c8c39287f0ad935b2406e84372dde237415082f30d6a0ad4351900caddf5b24b75c4372b155b2635a96eb2dde5b22b6ac1290aad5b26b6480310c32115c448880f110e43d421b804311b2019c12f96d505de1804153936320115bd60d3816d06fe488ab79c4cf049d5bc626987f30fde1cc43cc95b9a77e1214adc8486add35ba410856ef8d6a5bac30484372daa57b43518d1cadab186401884571122203c44390f5008601949d98067022a055412f820b2daa0bbab76d3bf2ca15bae35a8dfcadd3040c10656e7874e285ab72c6ab19295b8e0b48c86adc31ddc3f756df809a054ab6ec18b255d5b6e0c5820cadb3062c94556d782be4f52952d2a521b15b560c596d3854e02b2b68c61f0ced4a7e4098889253d48de22592930d3e41a42b39236a2f714148bd56cf82ca493e3a7924ead9b15a40ba85a4ad97464c61e56c991b23372b0cc5e52c315b1e12891b4833f013c068819f271d5b1630487eead8710bc0b6820aad8306cc84d54d980165362aa5c1572a965362a27c5fd289d53660ab93cc91ab146ca6c471d8e3a23542fa56bf912658ea401c51910055af60bd85a2ad770d741a456b98c3a5092b5bc6c32d6b1ad476b56b3860a0c1c147562582ae3ac2acac03b2b29483eb12920ead63222ca6e56af89b206bc06456adaac63b82a91c02d224e09b4a9156ab8a1a062cb2b56258022004c06681a302d65892908c609242122fe39487250bad20c645f8831023150ee024943aad535874b53d681115150ee016943aa38f13648e356a58fb2452a046c1a301195a8eaf2831b0e22168ab50c7770fe5067e01b8125033d5a7e1fa843aad3b1c8c2aa45db8ac2176ab4dc40b1f795a661fc87a6a387136c02091c2ad2f580c8225695854e1a6aadbc7630ede56dab49c59f0a521fa2b48c64709150c9626d82c911420c94064568fad02202ab46c2190c295a2e28a92e0a9cb0104a7254398ac650e2b44c05b2d0f146424556858076473ab41c01f04895a0644494dcacff136c392872705921a82b3ec0ef004959ee1818307048559e62f79044acef000cab656718f2e59c2b3ad2310d8659ce355904eace317f43f8566f809e4942b36c27904e20d226d2c6c31b4959aeb018da2acd31e2c3f5566782060d22af8c0c5094a1364012828f01820424af856658d6a3692b31c01f04795986166909aa32713548c9565f8f2e2282b2ec37325454ea62af965c82fb12d40be93a8acbb056c2c340b7803212d40b98789016e0282b2dc4b527e9596620785eb03c10a1e10b8286ac9f0c4c11e54f3822a154a143c37f050d48261bf8171295e53cc90480a6ac93180c8d655f786fe0f62af8c3fd028a070aaf1d1ad0b421df491e51ad8b4a46b42d155cf8be255fe20681e0a8cf058c756515b905e456c74c53d184764f429afc01326bd504e181830704894f9e0b181691f694dfe892809ca6bb157c0af8588a68b058c757530f88961254492530388560f72975c4a30d01464e393872900b6122a792c1631dc53abe75781691d4d311e7d181691f85309e06a82bb035a0302610c4c1097e431a60dc5e10bda34b2086c0d5057e319ca0984db0d3e043417986e7086e1e9260bccd30bda) (ReplayFast.packedGroup 6 0x34e03c9193187618fc03c8bf10b56034c0278341068e1c9c15980c103862ef41bf813d180a3b840b18a9680f301e402795f9036e528cbba8c3291cf239c83954a3ab76124ca5155bb836e01e4afc8ef6836f56ec0db5775889200e48e455bb860a2ef2accc15d24f9528e15995baa4fb00bc57c41b7836e013c06982b32b3249f498548eb8072124c92541b7a83a1aac6ad80d32ee623ac77d8ead2ee618fc15980d3009e031424f80c111d600e4afc849325021194a5196252b4206dc0c089eaaee71aac03c8eeeaedb127c9b8422792de089c4bc576785460a847f15765805e3aea03cd41d00f15d8635a8de8a20b1364882575f85660a225c8c44f09421a045c8867eae831aac3548dd8a66317bc2f08d8280f301e4afc8d630d56356a633c6bf1bd9309e0b29740871705941c54aa187ba2a840c041a98d7e3c8a03cc079035210ac0698c66835301e4093804f184e034c159828901825acc14580150352068c92686db26615d760938609255d45be8b7815d02d23a62ba4c1571d395d1601888892eb95cce35f8fd0ae4345541ea571b8c061dcc3f756b9821e122a792d7332bb9302e0b28f2480f30acc88284d900f2452401895f918164f64944861d0d562f9478d55f18d563e229ecc6ab1d65302e75f828b06e60a74a6e8ee1110e55ec8788ead1e123a5c0ab8bc68cab1aac80e40798566013c06986552bf2302c12f80792be2084c15991492d723afc944c6ab1d8d302e15980d3009e302c93e808298475ac440a4c0b8caa0acc88296b32292013c06980c109b2150403b85472be2007c10d8c0b07ee0bb2605c12b020600c49f281c327b2308c04e88151026222c45494dd17ce580c6054c23894e05540a8928906fe308ab6dc6ab20431afc8104655856619529eccbbb176e4f9232ac0d329161144afc96db050a034c9ec96b32b761b4436e87230c6a29245258655148d3016bb08c04adb7013c069927d010d5b363bf96ccab77013c06980c1177a0a241fe801529451dae3b595ba865317bc194567b8be242cab12c1651e0d456636d915898473abc9a28165184555ceba48e2302c63942a64c81f1042222440692ad08ad11bead68f1e82035dccbba810108de236401880950132204440a88931116115ca6e94c91d8a3c2c32994bf2ae63e840c48a9109225894755557381ba049c95e91fb092201040188099102622a45a285df2e35532623797752ee623640188099102a222c22b86172ae600c404c88151116115c30b881121ea236406e81270c0a5b6c01b8277257a47ecb3d849100825c6c628909923aa5324a0a571b8062026440a888b08ae204444990f511b2130c35f80af0ca6062ca5f92af215d5b6e0188099102a222ca6e88d91d89589601888151116115c40888932e6a194ca5f90a0aae75c14b6d4bcb8d5634ba5e4c40d077504062379775020223645e58eb1179255b60b28f12979323640188eb11e1602648d28bc8820355b4bb9845101ba0402ab6c46f2ada55ccb12971aa86350c40a8571b91b25b6e01893810062402c7c38099102220544098893111622a4bb28456ac4b55ccab6846f11b200c404c94fd1022205440984f51126222c454845729ba402c35f8653203e52fc2c990132c3a5d12ab9c46f11b200c49c08e3aa83f507cad6529784ee00dc10b92972e094ece02592f288df236401897732eea5b6c23793b1012e185c4088813112622a4b8293b2979700c404b881311522f2a9d9c61d2ece3e1a5e5c8d91d622f2c78997351e152f2e46c8f0b179323645a286ab2c061afc2ef8f1f1e324ecc790446f91b211bc75881631dcd11be46c962502aa3ac474e81651e265c6c7628f0b0ad223645e48bcb0062130cab9861708ae2f9435588871e323c7ca0684d70bee11bc780557384ee00dc2b497212bb62f5c9af821502a20e0c1fe957316ae5cee27f84f2ae3715a446c94dd110e43d4b9d959d099e0ad478f56dbaee60374b6d93b10c2e049cbaf861d01ba236480588d90d561afc80e901f056a5c6ab6dd7752ee6236478581552eda5b6abbcc13b04795b6e06e88d91d8a537414e888711163b9c87a88ab08563c2cb6d9777854e0bcabbac8d91c055dcebb4956caee31afc6985769aed25db646c976caedf1afc775576dabda5dae3558f1eaed3236478555af84ea09bc1a4556d91b2380c65695651d89417e15895ae92030634480956c9f433e840b181691f813e867d0816520bd5d9e8059765ac06194ca5f9744aec71aac7425761853a3b82bafc277248247eabaec4570c2e19f2badc4bd09bd5d66079815084ab095412c8348aeaf43d4b115743896619f497597430b4917162e2848aaeab453c34d573b8ad24764b9d959d86fe5672ba9cee702d23c4aba8c15f06755d3e02a849101121ccc2ab574da4f21fda87ec35900864364057824b21f95d2e60d8d210bce349aba4c16502d238729bfc03102d24dfc90ac753242957fe2ff95fea87712f4a1d57478be646a287ec0fb07de43f2590c7c916410ee6924821706e61a0411e874d06160ee2ba2d019281a4002ba1c15526655d060ab8f6c9e573f040af8f2aae7f0634ab6573d856258cab9cd5e7175951a60e881d928d15b6e2618b450166177cb6d5423808653d42619423016138e6b0e8e38ae6f0a9c12f82eeadc3062ca1a54df8c2e5c1246ec1952829))) (q (ReplayFast.packedGroup 6 0x602c7ed826d19bd602e133826b19dd2b7e3698adeb0131ba437185748937230c471849aa28b1144c0342f5a28a0bd2c03d8071f0e18747d558078c32186c7bf5805832e254ab0ac043005a5852c01c449282e12aac00c4c320c657f2bffc5ef247257f2bfec03129ee5e92bfdd41528b25d6abfcc1ab036259b2973c02925ce52fabfbc4d726d15fd62579606afe71434bf8c4cd02ca3e7abf7c15706762044a93568f80965faaaf4c04928d9540ea7b8096961b308c93e4afd803e054a57bc08b010e014c9f24af5859a4392441d7a502be54e21d6d68f29e90ea61d483ad076a0ebc58843ad87522bf41d98af487530ea41d683a515ed10463e483950822220caf44b078e761d5ca81919e8eb71d6c363875e96070c0c1af834888331f543d0441588320c8c20a4b0187620e7c5864ac787120a3a561c4a70e952b065608b01158616cc5834ac196062b042d68ac6960716bc2d88b02961f0e441d583a3161d5fb602a848f00724b8c043852b2c9a5c3abf5d60328b24ef2bf4c03d237a44bc0bc80e6afcf032c93556af80b6522cb5780e8a21700ac88557e58072123c02a8088af8709b41338cd6af070594771534d8c124d32bb2c4b72f854e1e2599386ad9b0e6cbc1441386aa104a5c8c449172130462f78c10a68b0e349a242198c46086254ec7031539567e25b95cca81f15c4b664b3b80625d9205bc011016d20ce049883296432c8459d5171a2e252927cfd40f2b3e20447cf57e3807a4fcabf0c56f03724802befc18d28b7130c021945b09bd5f762d78ee4a6ab012c3cb84d70d3e1a64153863b26a95f6e3cb97d989ae1a62b8bc5af2e2d5eee266809121ea209c00493bca69b10d49a6522f82be133c0c6922f102251bc00080032791314e16481b918a554a621b96c4a9ef204440a8893111652fc3298456a893124c92c52c5ac8a561424f92c4a0cb5e4c0659136a0c722a4bdd88a6a0ab00d48de5025831a29f230ac48d24b1086610c86450c293f9e3b992eb270d394ea948eea9b5f0994a7b4cfd9dc25f647708cfd20aa418cb15902511761afc15a82891dd60bcc178821b08660a0267eccfd2c5640948318ee1005a5f6c6d790651ca6130c021956529924d6c7f35065afb636bc83291c11fcd470e8ef805b2891419677086ab2696470c83257db805a3b8489a94271fce004413594dd1122203ca7a8e5323be5f6297ac02d101a222c97a94f4afb31aac83257d782860a32831cee10d6a418ab92c0292e494406015910129e9031e26d80c6a8db12f4a3657d58d3222e4577440f881e3baabe9c50108c555c69d1816b2ae1031e9c482c90036007425580c725be0a3abe8c03909260212968c01325a15f3e8c6931caf9b0f041464fe99e7240bc0cb8e3e9fa73f4c7f457cb8036005404357c985260a6c8094b518f9e2d42be3c7b50f7a1ebc5964b518f922d42b4fc2e506ca5a7abe2c4b7274d4fe602190fd80ce43f49da48c997fa05949fc88c90002206ca3757c382e600f405353878ee64e1a916c77324594e9e0b593a6af83145c2ba52a181aa0afc95052558ac6140c92a57bf8c1e4c12992c44900224c92bdec189244558a62b7844b2c515eee41a90f512015a4e40f88952e5d56de2fc856325c21e5c28a95b72d255ee6aa7801127e55b76a0a81272db95ede0dc85d8ae4f135cb9357b5814600543fb52538c02494abd9c56b0ada135c3cb86810cfe1a643b6941aaf63057c8cd57af920e1d5abd6c02901395eae0b8921a98a7013c629425784ae184c3265023831a5052551c09b1032205c47291230937126c33b441383a6104a54ec35106212a6e54d829705263f8a54dd023053a3f521cccbef0d3d0e4e1cc839315462a6c1c88a9c95470e8c1cb8aa296572cacbd58b270f7a2d3abd5c7bb0fa62cba595c7cf0f9a1ed459554c18a7e5302bd4c449095a41a22e3c0c50802030a2e0c5c70b8212aabd3c4b326e15e960af8096af47057414b809caf4312f4a39410b89de042c07a55fb808657ea502ca0505b2280ab7bc48f2ded5e7e02d84d5090d5e760bb93a4af37130c86c579982d64e8a90ec4d724395af63bf96bcaadf05dcab7579782de5e02bcac4b320d15e4e03c94e6af23010c88e51fd854e5aca53cc4db21ca47f40634973881225ca539ca7303aa07345534a7394f20744539578f945628c41cd8a3eaf1b039c89751c9889200f48e454b1915252c4453578b806a0c1aa1ad43510215e262599292af0f055c8cd92c7902622a4b01490d921a22f42894307860e0c2422592c6af0b013cbba57838dfe57aa1bac32306e95e062b48878aeff055c7a34a9782ce2a5abbec2b301a55b3628b96ccaef744e498f57738c2e46c2b9dc7430f0553ce28694f2978f528c04b449d8ac212745e352fba5f64c62b66c0f32e755a8e1b096a2a2ff47048bf56a181e64eeab1ec8ab09bd57e621696a0ab7712ccb66517fa2fe1aac75f544d8a061dcca268bf397e61594b1e559d8ee619f2a51c81111264c628bfcbc90d5645fa927c4d927c145fe03c8ca6a20b157c0ad924e986700ac6194bc9805609ac9fd47518ea22f22627c049244e4bec8934c338542301604c8815101a4eda54bc7550b15034e2b481752b3901e68e0807901a657e45e740d3aee6034c0dbc039092645fa069c6ab00f2034ca0e8b8281a701e40699105189d) (q (ReplayFast.packedGroup 6 0x198c12c83cb079a080c16082590856198c03a8aab160e0f2c1df882f013e36849248294905f198c03b8a1c8de7198c03a8aab160e0964379820307960efc1e6882f013f53c404f482f85823772379c66300ea2c1c12c83cb06c204b46b086d1806a027a331c36103fe04b4039953d00ee09641df91cf063a1c2c1458b4b167d107e77881651d510de66138f2a86eb03a4bc980e480eb01dc20f807503fe54f45a0407586c20dd4101812d04b20f341e5837902960dd4101841f00ee2c1c03a89e302ca3a9414d8eb08297289c4ec8583143d01d6101825900f2106c55583cb077e0d84368801300ea052c8ad86628da30c0c20d83a1063a1b4447e8af686f30dd4101841f155609641e583bf079a0e3447989e914d2294c5198a6b0de61cec298882f14b20de4439887d2a5923ce03b8a1d04b20f345268675236d0dd603b8a1d04b20f2c1e682c106e90e8613b95ea86eb107c03b825907960efc1e6838d148a278c52691b70cea29a45298a330f861bcc39d83a1120623fc479886f06ea2b9a8dbcaab160e3c4a20fc25906c2107c096842f22cd107e385807706c20c7401b841f00f6473a20fc3610e160c743918259060657ac8b3841f2cd901de12c83cb079a151cc2082c104b260ec21580770796610404f842d15562c1cc1f91b700f2610c6ee86b51ba1610e08090830d66421ac20d83b00fa60fe12c842b158160f62688494b0772c1ca73407786c201dc09657c98d6a411aba9c6b519e50a56be48ddd052a364ab5dcb8902ca2fdaa55c4a900492aae12c83bf29565d4c298983b2ea65aecc1e84a1155560f612c83cd2ea614f41e5983b2d76169c2548aab8e461b7436883450e4e0d842a3831d2e1e4e5455556bb84b25d4c10183bf06c2180cb5d983d08815aee12c83bf08365a44b5d583d87ea0a2ac1dd75304062b02c1cd6bb0e4e2cfaba9c25907960f342d190272df30efc924562584e2576a9cac03700e24e52af5c0372482021aad9d6251d592c1e12c83cd0cf92956636826b1b150b061608a5493bf3c5c0af8d6487db27bc4ef89f107da2c1a544cfbf1bb6055c7b5471d89421a0a234c4af08d10fc639b85b107e21c721bbc3eb06ed0e861d095ea950b2a1432f8a88956b198455a4f9b93da197c4f44f278bca17847c84aab8c9a2cfa52fcfa70bd241da331c6631555294625b867a93ff29444ff8fa702b23d2a528d0531e8e056c7cd49ff82ce0584793425984b24924ad942c182aa294416049fb893e128c2ec49f993f6297c4ff85ad13f12bc65788ee4ad473bac77285e71dc1297e2d785b114bd5a46157821b051d579602f84d32d21576e10a8240a2df128425485a0954745bc5518d54999345fc6644d7d9b0e45fc6be439f93b2277c1cf89eea91f523c51a839d144d523e1da83a114313ca67948ee0a86316ccaa349fb94ce295c2d989fa99fb5c3c24284d30c65309639187250fd12ade32d8ae0950f2adc3328659150d2ade544865b156d06fe1fb81be983b12148b04bed8e4a0fe4b5d4b7d889619325a5c3f50e4e096cb5d4a6d8cb629b20dfc14b037d2b061b0812c952b185c32f8a94954745bc6a681611ab9198e5408663155d2a66b7e8d64829750c40a54a9592d619844e0425984b256ca4d7c5830b0226ba549c0292df129462c1858114a109661b083f304b210e410b95da95170a8c3aa8aa294ef29dc5bb8b8502ce2df253bca77184a058c5fa4a7782ca05a45f642b780b20adc0604a558582279c2be89e49167374435e8da0858327bc52a857f14c909661f9836106361b44b5d871504b24d7c12891488533292c32f8a4684b307ac0fa836106361c541f986d12d761b4ca47983d03fe4aec38586d722f2080cb5181cb042e579408a8303029a129c2518a8b0ade22cc341914930760a9c128825b05820b0c12c8241004e60fc53b8b4b15260a647658ee70536355214cca951ac20a646a94a95852e0a8cba990311c9233cc60e9838952733f454982970546412a549cda30532378a53bcac119fa29dc54981691abd2a4e54a8a990afa2a4a53bd0c71a4229dc73b583f8a6a121c292583d855e4522aedc361063604b438a95dab0770fcc1ae83030e4a4c6cb5d821b298560e601684cd27aa025ca99c815101a204487a9532b06f2a348b08b40b06b049c249808aa5370154093929ab06718c423154c7824e015424894c6ae3300a4b8c583180025faac17c5270fd160b62e6869884bb120c242860f04ba1bbc98a8573252560ae0dc909aa84b18741359424a50b00f425a9284b05305cc8de546d8ee63baa7cfc4cd1f3d4df6018937d277920c625e802d00925d6ca3688a9114e22ac4448893101a1154a54806709ee03f41ac88310a21609e92482170cfe1a0431486232e9a1d0c90c86ef0ae212aac12c4b527ea608e00a9266b04300d406580a2b03f130c443888b21ea224c4559415263a16bc26f581d856a0a2ac0cc9ed303227a437a871ab03327b4c0c981b8cca275ac0cc9ed303255144ee581986be1c5411b865913c627ac12991610c1e0a042478634b02f12cc2b187732aaa169427a815511bd4c96268954f091a4c92c0ac251059d604e26d84aa91ab049cad8827b04e623540d881ab16ae5a7447e48d5ab62049c06e88bf041e4754210808511aa23f2c08c10109664a7ac07c6ab206560363a487f6b017) (ReplayFast.packedGroup 6 0xbecc4783e503a61c0c59987090a7614a43998b3d166a2bac39085af29322d241d387cb0826457c4408263100d5266a4c838d074a0e3c5588b1f0b3a5cea381d16716260d4438195491056217418783a315fd623e07d80ff14f614dc59a588da2ce2c4c39183f506d2465c36c87090e0e2cccc468aeb05ca0944220834904fa04a40e580f7043e2a7453d588d8cc22d0ac45c36f0a92457459e87cb1691622609e83fd167d5ebe3049166aa0f0fa458f549b86d210e41fa82d7161521d60fa9216861b10b43d5838d0fce1f8c59e8b490dfe2bfc33988752a0e2c2c55883c1163e1cec3ab890310be0c3410f822329362baa43ac6ff071a19cca838ab107822c7c1f4873b10ea5ebaa83c5812a0d621e57582eb149d621628185a2b1074efc24558818e12465ac3fc5e30bc23da202bc057019157861a895e0b0fb160c74c58798e3e61e2c3dc6d3232d61e6126887cb0ef1be48b258758e4e096c1a458738d32096c34f4b3995c2196c59c5871974251fa6aac1671aa961be3cb92e10a661fc2c36c02f053a0262c35c4af08c561a612b864d089e0092c33c4b30d015a76394969cb0cb12cc26d94f9243248f4c095863ae4a45228aac25122a9618610d8280b0bf587cac457018a065c02ae9c6072ba5578e24886452b45494e5328a630f8a28ea3b5c42f24a513fe8d695e309fe1daac2ec7290e4e120ac2dc36b06da1552bfbc67909555a16a0b97f6a60f085c9839684b0b315c4ac4585786ba0d94121553daa7a1a0238ed53d0e3961563b0876d243158163e08996aa7b1da43bd9218a85700b4a15490dac0a4c5a484c4db05920a24145801b0046032496f983a91df12dc341803b274a492410b9685079254f23c7c0cd2add1ce6ab183b68e370cf419782828df712d405346cb87ee071a363c6fb11de1c6c36386cb121a1e3a37dc909229a1e3c36685128d9f035404681a300320302306c6fb0e7218343675459898602bca2c95fca8472244407888721ea508ac29c8c328fa1622c28c02d236f01248db8066b09f124c46ac5ff11a954ae2f0855b2a555de689188ad915a58721d0c27707425f2cbbc808ab09b135cc25d36f110d61260a68aa2b08f16ec15398458f161a7abb6d76d2375610e36186b51d964fb4773584185925abab02c043098600b4b02543b912650eac1fd74d0d0160ee25b84aab0731f743d143778e760ddac19c1ed0176037ac0bc37d07a522d645a8afaae4b0944a788282ad770e249245667910e222cabc88ab0bbe5d6ab2bd12d2f3d5896144828b043a0e04982561f87024922b08c33b118157ae2769588aba31b0c756553d848a0d7ca99c71106354c1e98382448bf317e4c0b52f580864bd44108abe876f12bc92482170c5600fc1db45c78b8e070aa8fc02d257e53d2a78c32f059d52ae02f8647090d50c625b9820a853135c89450fb80aa124487d5395805a5322602c02f18094cee15091f0a5bb0124b088066a3af091c8dbc65b2c751ec63b486ee85c3275c17089e087e315f40ea87b107e123de08c88f72a89218e1f987e5078610f22ccc5992c3d1bde37b943110c61c6a8cbc3692301458e1fc8aeea2b7100496e51558802599a813c6ff074e0c3254eca9d22c65522812c56d0ba53cae36386cd09f5047607e811c9e4f1c2cae84d4d8e160d8c18e41118222547a61cc3cd0fc610ea613c10500e12d3e1e595a8969703ec0ea9548967f0f24a1447598dfa0c3c4308801113a241c27d86cd0eb12c1e067913495ef4e9425a862b264216743414aed84d6550a452c669099e2292573cb812f1630e256ec55b0bc24bf2557c797155717f48eb4a6b82ae06344ea4a61a676447252ec53f0a721fca52cc1530301294ebe38b51166128d6067912e91f723ec8f84a3395ba2bb43d987c50f962d3a50fc5e52cad284e0bb914093fb0a9c55f48f3945e0e3c51a487d87de03ec40248738086130c04c97252a664d4a438c5ed0be23e9241eca6314ca1eb4533483b82ae3dc2417caaf0cca2a0237acf951e4e3e4a379c031232e1162285c44d089212842d2850a8ceb08ec11a871506064f44a5586638e96486220fc7ad1425106e1fa82e908810fb6c19863484b30fe43d2407180e209641df83612492455214ac3f90fba1102118c41f1aad01d68ad82951ab901ce3a2911680e301d42a18075204e09641b080710856106c09686f304ee1504c1c407180ea2c1c12c83cb077e0f341c6836100e6198c038812d0a7a150429581cb03d610bc11883ed14ca28d44fe8a5d0b5e04c41f580ff033a20f441d88bd10e21444366837687db1604522423193d227644f789ed13ce19d43e18f2080e3198c12c83cb00ea409c03992bb0e2e2aac58383bf079a0e341b083030de62fb4093852b0a7a1504af5807109d603d4285812f24c6127c25185d3029e0fdc0e381b308821eac11889e913b227bc4f686f50cea0fb2118d6bb149a287433a858114c101c60388231006e4e54ae489150b0224ca379c0372c49198e0398075204e2aac583825907963b4c789866305364aec6ae466380ea150450e407380ea409c1b081ff2a7a04b403991ce8297056c812409f9d52056c74940778946127c1fb83f90bb901d612c83cb0cc60d8404f812d0da22aac03a8d5d0cc609641e583cd029601dc33182590de60f343398a4c852b353c0ad8d4c813f))))) (q (q (q (ReplayFast.packedGroup 6 0x16643bf8015002616342e487892e9916363bf80152e9a138c00986050b1a166c8a4815107f605342cb8591038e043c27945918b3616343b3978102a20534ac4914907f60d1c0e344e3898e005c33c84e30956166491085910c461c3427e923d0dfb1c8c2a644e3898e1d9c11c862309b61354ad0922109c645ec378c7231519138e26d84d52b4218ac26384d9094e1d9c3b982390076004c33c8a8d0e464574ac4833109e614bc2d084e302aa1bc437e8dd90d5637b237ec6fd0d7e374a37ec6a90bce375a378c03726661bf43788d0d20ea511483f46fda0f2341ca22906e8de31aa42f3907c8a273bac14b8eda898f00dc00b86230c5619e43869221098e1b3c255923d23261252263c0130cf218ac00b803b006e4884289877f002a188c26386f10ad25d32378c6f10ece1dcc25586cb0976038c24a80e108ee1bf48bd870317261d649528b588eb3207cc088c370e771aa461a46fd8b4207cc2a846f18c0a0382263c6790c5600dc91087670ee61dfc11c80130dfa129c8a486cb098e165c302852d09e6562419a8341068a10f417b82ce898f19e431580370dfa129c36586232292527425d80130c2e1c3401d823b2442144c3b387730efe01cc11c8015004e1bc4ac4917b268213cc0aa850d0a2e1cec26393b120ea1aa483944c7854e131c44a88991112209422b875921b234343548d0a8eb3398c3548e60898f131ca54931d19291ceeba08d628de30cd41a08345059e0a3417b843d25e2394c3788bd48e072e0c3558b8a8de31bc438187bb0f9a2c6c1d78ab88e071c0c395c7b514c51c0e58b83af15651bc63788b050cb62b4a37ec70d0cf218ac00b80372442004431184ab09fa48f460384948de31eec3e68b088d9f135424a45138ece188c38687230a7e562491e84198a6613ca16bca0105ae2852039d221083200dc11c80170c4618ac33c870d00e6144c36584a70d9e21945cc46cf8e4a1dd4c1346cba5261252289c73f0e4a00ec00986cf0f4251fc3d4931b0eea1dccb6f8413030e2a8c54340738e4a01ccc1e84aa8833488433c85130e7e1c9411c86230e1a1064ac445138e7e188c33c870d0d961e7c3cb92210a251b2e33c82390c461c343658a8d0d9f1f548ae832f22951b2e39280170dc2243c03984aa8beb1c345cc44198e7e17d420c87a10f52104c54645f58076005c2d185f50eea1dcc3ea8a8d0d2612ac2b881870c1b2a8c41745f58e7e144c19e832f0c9a457454645a38022134c24284ed2525144e9a380170e4a1e8c039906689fb1ca43a095ea89f75a14257846489f3113c94644e3966e458459c4413867a1e6432543e9857a48721f2c2b30d9d0f2e249803930d612bc9eb850124c6129c9fe838915fa2b1a1ccc1ff242d0dde10b95c086473abc6a7430d8e861e1a131c7070c5d07ae1978331065a0cd419994b2811709e401b808b2f960d8411e412f825e5e0c6aa8dac825f3abc6bc410380a259f207cc56f09b25eda038c0f9232e07ac08187e31692098c0388a4f15fe19cc7738ee1061a04bc575430d85d60bee3618eca825f0bec35582e907323e8a038c2630fce2cf43f18b490f5607ac081807114f610b41868b1307960efc5588aff163e1604339873b0eb6240c47f8905105a21bc46b837707d22b3458585f50b56293c05d83e503820c8c097919e87cb17d42d586cb01ce03dc8c4430d80e20c3453d42638fce2cf40388a7b03b22ac413183cb16260c361a8830c84c71f9c59e807114f6075456683f7149e1f8c5a481eb02060da4391843905d60ba45758aff0ce63b9c33e83991dc248842f48ee52dda568432d8b4683d7104c3f18b4903d6098c58941eb871a3c9a081c0f9232e01c453d8a4f03da2b3407d81f91562072c3f1842f086e2d240f58b13073a040c57f439dac563b2a0f5c3510dfe0ecc8b2410386d20ed41ce8b49163e0fcc61c407183d6152459e83e516262d3c0388ab10206041c56685d7166a16bc0e88543166645e42bf85a31f7d0f961f2841381f2465a1f2c7e31692098c37f87ab0a922cf429b8543166a2ccc271857d09f62274482875f0ce62bfa1a7c7e3232d0beea4d8eca83d707fc52740f98e162c4c3848b330e0a2d2439680f903d62c8c1f2826387622bfa0f5c70b162603e453d83510e122ccc39682fb0e0e2d0c3828b4904c60e9ca44885b10c220048a6889d082614bc59e857d0f961d6207cc709166607ac56687051692152459e857d0a6e2cd4378988f01f107ae396872f0e162c4c3848b330de213e427e8b2307ee07acac78441071a0c3c1a7988689fb1c2459984f90e0a2d243858b130de20d34a4344f9820614dc59a84e30e0a2d242a48b3d0afa1cbc3838b430e162c4c37886d90e46216c430880110de2274483958309f22ac428984fd161661d48aa8b470cae2baa289c72d0e162c4c3828b4907ee0ff45918b1f31165b3227ec72d0e0e2d0c3858b130e0a2d2427e8b23074e622c30c875a89fb563c1c683c12a0d0f96c468b0b0e162c4c17d870716862d2437e8a7b06a20c3c42d8861100245343ff889d120e0f94209852f167a15f427e8f2b0c321d72209ca7b0dfa13d44d389a9166a153c39084e301fa1cac289952d0bbe1834262855b26d616ea1f2d14d0e162c4c1a882fb0daa61e45a58b47167a14bc59a8721116e21f423582490c99098e8b38b1306a2) (q (ReplayFast.packedGroup 6 0x12ac36780e3086e038205fc073006e096c31584950166488419187610076004425384fd09161c9cac484e90de203a406f80e080e7096c91083230ec21dd403980130cf2138a059c10704b602fc91083230ec21dd403982390076004c05982f7084a1824097818905c2354a212c7f10e825bbc29f85330b2d02ce05f83230eea096c0838073006e00ec00b862b0cf21f943a084ab0d9602cc0c481e7092a134423b89f91ba61aac6f240b38c46096c00b867906461d04255862b006e1b2c23c86cf09761f8c30b8107017e48843b08775047200ec0138013150e2a8c097814d28ba10940c59149059e0a9c1a29589100211dc27984f5016511663558dde816734d4059881f1112358c22c86ab1b71200669a88011042225c6ac95ad1ac52006a8580b5008631ba23cc4790c911d06315825b24420c8c3ba8037002219e425384fd092a122c3939826817f19e4315803704b602fc36783230eea12549109193304d1bc630487e303fe15422e4c2ef057e527206fc7e308460ba4219855128f6015a05fc5c9017e0c8c3ba8107006e08e401d862b0de204bc0c480df01c2275c17b86650fc627b206fc0df0e811bc62e480bf06461dd411c862b0de251743a0cedd0e823b32378c0370076038c19187610eea096c03980130cf210dc910860909c75bbc3f895890a7e14cc27145c9817e00dc3158ca2817f185c9d88617004e096c22b888721ea18ac0839221017e0c8c3ba80370076005c33c8169154632845d785c9095612ec36791492c4637da05fc3230eea041c01b803b004e004c31586790c2e2f045df8ef11952115c44390f52762055455185c92292609c0a682a7017e12ec37847ffb03627b23a0c26d052e2802378d0d91bfd0c8e31583231df218ac35f8eee8b931d04c2c432380760c8c6b286bf1ab50c8e30b8027020e0c8c2e486f11e0e3c3c2f18f088de3115c44588ab0c021afcb0e8f1c8c033c5c2f38f108b93185c91093b10b9205a40af86012d5a3a5a300c617004e115c44588ab0d56137c35f961d049e1ffc78e45c98c2e009c0838457111622ac9108f070d56137c35f84bf219e1ffc86445bf8d86168e35f8eda8b1b1b0c76944cb8d7e370a263d1871de10c8e12d8037002218ac91084c7092a1344b43425b820e08e401d80170022188c33c858d04b60c8c265832d06724574546890f22c212ac2df84848997132c3b482390b1a096c37880132b12131c546853b2775132e01d8239020e163412d83230de2005c00986230cf21c343c186e7292e1d0c26385c92dbe2a8c0c38aad0cb62a02191c7750c021f840c4882f025f0c8c097816302ce357212dc25b020e18ac7778f0709963c222cdd87322c21a6212dc037004e18ac30b859b10b6096c43086ab100206a212dc70d0472163401d8037105a48843f287e1151a096c177860901d1096e311949d04b6168c8b048618d7e3be2416ca070d7e1b0c3328a4b0fc20d3c17b8eda8b3716342ef8107006e009c31586170b36348468284bf2361166e083862b0b363bc23e5c6bf210d166e910858d0bbe041c013861708ae221c448888b1126203c455985109be12fc61085a3213d16362c680370c5648843e587ff0b36009c30b882d10b7328c22b888b11565874655482d8b1a48843e585a30ffe166c11c862b10023bcc2f0961d1672229c31d96bf1dd91bc639386f08b4719e494994fb0b45200691087ff004e185c22b88871122222c449880f11565874c288eff178a168a3ffc073098e5f623e5c58d0b3600ec01380110c56185c3e586ab1dee115c44388911116224c40788ab2c3a1ffc6f2965130a237323ffd61d23ae3c6cb288f028f97163401b87a98d5632ba2cdc58d020e166c3c3c6ab1e291d7e35590a28ebb1aac692459b8b1a48840838073006e009c311862b0c2e166c39385a30c9a096c8a4459b8d321a6c25d84d709a6136c1538ef108ae221c44890f51126203c2cd8c8f1a22607c690459bb0a24364733458d820e01cc01b80270c56185c2c6859b0eba1a6434d84bb09b60a9c73890771a2e115c8ca90d88ebb166c2c68107006e009c31586170c761c9c62490771a2e131c22b90b3110e224c2d19095098a557a2d1c6790b464a4c3a095888b3716340838037004e188c315875d216e166c08380111896312424486a90a2e42e43b095888ebb185c83b8d17216e15b484a458d8c563bbc265858c8eb737ec98c8e04899700dc01d80270c46185c6538d5b08ae221c44890f51126206c40794710eb63c3426593191df64524153949d21b25e7c6fe475b806e329c5db8073002e009c00886790eb612acc39869909fa30723adcbb9176a12ec26d93f91bf916360398037004e004431586171dde2edc6538f0908ae594426388871df6224c98c97d91e1915b697d84568a9b0044009851709e6129c24244e389e6129cc1344c78e4e005c3118679121e12aca4b856b2b1112062b69588820f19e4263858d0472138c54687270ece00dc00b86230e1a488491e84ab22f64d042ab854d020e12043268331025a07cc2c8c591140d1d668bd93ba8e07488491e459ba93a4522271c58d09c6131c3b38773006e08e401d8017002a004c31186790e1a1c8c8ae832d06620dbc91e958922f6153c25593bb0a2e193426e95170b33292432d8a068b2f13ccac445918cca292a2c6c59b002e) (ReplayFast.packedGroup 6 0x252254ac5cb10c906fe0ea81bf08922ae23a0ca950e810c5622784490046005c221862f062a08f255cc6b30d7e41ea559c4c71aad089e01197cc844b0efc1464223844e088c1128984955b10ec1e1828c953749243a1916c94f75a7c8a44a15866244c24e4c9c50cbe26fa0dfc1d5037e112436086bf205526a6392873f2431269e1a69026932b15f44a449738892112c03f849492df2a6c6d48d9b0522363a438c7070c691cee2a58082837f488425081d510e22e4439d81bf094a609a39dc4490e7525aeae3823c920b0cb436c91809207268c47fc66512c921c622581bf24421294a7c890f11fe21c42cd48ff894219fa438c4a1089e129492d873f22e506fe0ea8449094a21c40df878da9f230d20dfc449089630a43928723068e1c9c25484a5004218fc4e289c90f5a1ee43c689c7132a30c421583c3079e47bc8bf81be90e3488441647e5a6a243e2367c87120ee17cc7d346018b9226e43e089ba8b931f1c3e689ca8adb144cb0289988a271f3c3e489ca89fb1f3c4dc41d591fe144c0ea85c918f600b427e8deb171e2e34225890509421134252867f0d022e4430b95890e7e166c2b68dec8b9313f479092210a2600c448284a10cfe185c22b88871126172498c86ab1a3d17265c884a1094a1804416982689fb172427e88d911fd187e0ca90f689fb17240119267089207546e185130cda112c27e45c9920a144c0ea84491db617246e1952318f5172633689032c2e3b6a289c1d50892112c3f28dcf20ea25ac76d86cf200a0a4c28990af0c3e110c4bc4513889607543f28dcf0b923ecc4b58513188a310c41646cf8b92112c3f28fb303aa373c4b58513188a310c226896f0d9e42ba4b7c5c908961f940ea8dcf12d63b6c336829b06ea246a4b5c44b0fca25ac85786b5213925ae22581d50fca373c22490750b923ecc25284a11886113c622890f24b6429403c8e6f2e6a4272487c4a10d011f960ea8d6508921f9477c45138a26243a3f2c96f12d63bac0b184a12762185c33f979302021f9476d496f8b923ad24b5c5c91d6a07546b284491df23c3c7928f172c8e5e4c79081010d7a3b6a487cedb0b923bac21f8972920f4614497490588963c12481c44921221ad483f48ff88923be246bd0f511265cba45bc04b26f921f632c865b12d521beab48861a4ba091a400d1850d39194612986508ff3218478747e59dd607542e482d1081210fc072892283ab0754787474192ce19944e041d588923be43618edb002e1d04a1380cf1c0e1b0c76d874127da005ca1380cf0fca112c26188011a2a00b43fc88871122222c87a880f1156460c9da81d509bd20063618edb0e824fb400b9427019e1f9440087f9005a32c2400c04b2fd612a425288871122222cb3390f5101e22ac69694152eb6075487747f98e82128498b47e58b9212846698df1005a4c5c2e4844b1f6612a4252981f2cce3f2a3a0c6c31db6008c9338f210d4a3c8a38ec391071e25ba32ed36f114d180625287e48b93180476d871d0892112c2e480d7092a1d0432e827f10fa099c4b247418c023b6c36192608cbb1c749d2897502d605dc0fc8eeb13220e441d583a313162694a2f897e8b93180476d85c90d863762300c5c90e821c7425080db01ba03546ec8c7b1a96200401684570c2e186433f8dea8b931d0438e844b0062172430080dd0ff2130c32e8d1500865594a6492a5200919763fc844908961c7430080dd0b9202a43a0849502021aac437865d172121be224844b0e3a180406e85c90e82125422784a512ca461417389a10d3a194ca8f8d328ff31124225871d0c0203742e48741092a00c4252909d1a3e5594807865d29ea4fec404936f218519760188023002e097c62b824122ce185c4d184570cba5bea32bd3d525ce195c9d846019e1e21bc76d85c90e8212a4250889d116e055427a86011dd61fe4b7e46018e821724437889d02aa3b6c45b84f5012a2f4c5ea84a1089e180475089df0c0a13fa300c71d09521284010814d2c6a062c0f78f1d2ff651e42f08600916f00c422a94fd110e0b54a71489d8062540a440c8a9168921be225882f90c242722e4c44b1e0a20bc76d85c910de21f6361900e90df1d0438e886f01a220bca738edb0062113c00e84a5221a0a4c68f8b7116de1fec25e86170d62469c9a18d33238e5d2a437c82f1db61b0c73a482f8b921d0438e844b01ba035464b8e6f1c7a01249a545c98e3a20bc73a80d523f2172476d482f8e3a218406a95ed105d21863618eda8e83112443087411db52186224907f0e3a036c06e80d51b86343473188611ff2112c224907500521294355826b25ba424a430c44920fe1aac42dd5ed212520be3558e88905b1284a9e48018896373c25484a5303e599c6f347e5a9f231a23a0c6c320fd1c762278017003a112c378930b230a24bc3298659125a571c49846f188924c3a367d85f0e39172635690c289fb373c63d8ded189e37aa271c4af30050eb613583ac897723f45cd4479895a140ca8944778ad25e22212c37f15fa0a32191c88b11565d6a184c1a72445096e262804b032a02bc9e1922a820f00b4b2040dfb0a622a205fc30901e65622059c33106365502039c0b306461dd412d8107006e08e401d862300e615143f28609025e062407480e10b922a1a039c0b30646096c01b803b002e18ac33c8073017e))) (q (ReplayFast.packedGroup 6 0x1bbc38687050e8117262e481d507c624d43da834f1261172620883e30fc619944984547923a241a208c3e3123220042e48411126a24bc49287e30a8d24961f181d50f6a45dc498480192321eac57f880106ca0f8c01187d91559200622784a508960b94400491d8b5616b44c189288407080c881473b9126557a1f1c3e30e7624c21f1c3e312d521f643e89690cca2712098c13110fa25a2483c5b1122d1eae00b801d094a0084225987330d21a6239dc3e30e751c268c286508d1b1e4c91a45099dce3f4ca88850887c7113c22583e312fa24c432c89068afb1c8c39287ea87c70f8c128892d0afa194c49746519392194c32c89c08afb113c5be43e3894a0f8c34f8411125e194c496897d0a8f196449843e3926601c41f187dd1262151c22784a5089620022a3c7090823113c225865087c724cc03889550046005c00e84a50042248c48e82d90a8e15f41f182230fb61a7449795c90d1a410c2f4904c87c7247416c83e3089e1294225893110020d5c98d8921082224b4b2687098cb224ba2bed22100e21c94227844d0af9151e48e9221126601c4392844f089a151c2bec7970f2a1bbc2fe892305b201c44aa84a90942008c00b801d00421fccae482230e1224bc2cf89270d1a15f48244547923a248c16c8071094a007406289550952128401180170042151c3d595c904461a74497931b0d1a2484821904d072a1784765893d20911eae30480708a8f37c44aa8f95095212840118017003a00847c889250a8e1fccae4853f0b3e1bd22a3c44b1f1e24943d585df0fb614e42a397fb1262249c488819929052626199953e93071134225810f0a492606128822e8a27144c03889988f5f01c43d789ce92fb128422784490e0e1a0431746738ce62b344be46738ce619c44e149778da61e8a4aac6f10896113c4bb9185125e09dc32c86531262255449643e187c210424bbc96b12621cee3788017003a1cea4b5c66512311cee39d808692c70654a1649618b5e26d24abc65b137d2556227844910e104c633281308cc70fe433149418bbe25aa49ec17b2ba524ee174983291db015467e482d87562c023dfc7bd16a11c2e01884568dcf134caf1429586d20a52337c5f711d90d3e382834e8c6f134ca5545c987f25a92038c74d00e1160e00a94268adb134c91b450badde5bc224ec02d2a69117e2649354887b024c24e443b89465eca1fbc49327ad0fae2598fe6871715dc1c5439b82ce573a17ec71308bd08a60388513133208a417489328453075403889bb0b921294225869d22d2270c111866112d9088e227844b230901c60ea87c100e104c6227844b10fa19344e2407180e20286011828880e301c409880a105d224c2050c071026207543d7822307f20284220844b089e437c4e2836510f9088e3e089cc80e30924098836901421ebc038843d07f215144d540718492151403840c98446259c4b1822912c101c609887af00e209240988723037e07541fc9221105a0324563948d0f7e18dc3598ec50c3a267a064c0a1026209241b4829505fa0e6c49280a102620da4124801d094a106c07080c930f62c7a1cdc017003a266a17ec2eb12490926098988103aa09248b387c71305092618580a102620da40ea87af16661c8c1fc843d244220b425484a10b3e1f1c124874f0a161efc31b8ec5045226da124c6b31e2504c628981d5049215b42898130844b065c74540a18a2602840ea822504931f1c4c942258142144c58281318a8a2642050cb0509521284112853b03fa08142d380a1049204c437385ff227909263d78934826310741c681fd004214ec101820503e20da4391801d0a5e044c1a4824905fa24848b3813085fb008ca61940282630084254814d05fa25544a08981026261f217ec2fd004212a40a683eb07ee160c49d8957073626b21fbce990262245a1f5c2fd127a24dc4a3839b87d60d4407d95e10e4243fa050c1fd0042005c2508205014212a40f8814d0bbe2a8c5914225960a1ebc254844d094a112c112833f066e0fe41fb83f30cc610744de898f12be17643858525131226d41cd97dc844b2bac5828369087612a42508023051a0f042d282248a171f1c4bb422580460894250868103aa2c143df86370a161f1c4a489b7135e19bc7894aeb966a07543d78b3308422c141b48aeb30721e9c59b969122b12cde25484a5035657ca59ac1d50f5e2ccc011926728052cce3e389bc960b2c143e081d496472c8c0fe820512292c8e0118017003a00844a481f92b910efe1f9835d077e10ea582c1d50a26265c59186008f5f075458287ae96470814498466389520d041f986628f5f1ed43d789ca960b07545828b2310ad1ee618187b896471ebc0ea4b058f5e1eec4dd47b98e4612a438592190e960efc79345138a262c140ea87b910af15144d2483f907e215a58fc4052c19266e2a4808892d725ac3dd899a96373b74749815d1aad2c5e4b5899296271c14482c90513511ee63e487d313751ede3dc87b68adb15b40ea4b0b889e11243c84b09889e1124131496b8fa61ef44de47bf8046005c4b5824489fb1f4c27e47b98f7e26f43dc89b88f7f1f443df89cc8a27144c0ea4637889e11243838636960b1f240ea450b89521c242854aff894a2bf61fa963695d7008c9334acd8cde25e2563c4a1002e029a54ec0fb15391f0e4a7894d0f86) (q (ReplayFast.packedGroup 6 0x7e4254802103da05340ff80a1094208142cf81cb00fa101c12481dd04862a8c3e183188493076c0fc84a9004207b40a690e7040a1f7412483748633250c49b80fb0631090e0ed84490896090a1bac4a900420534250859f1362253c4c689bb22ea2572064c0a1121d01f605081db0f5e01f43f381dd12e6172443e407d83ba076c224844b019201f424a4319929a24dca4189448193028425484a10b3e03243f487ae819302843d78549074a1cb4050854903b601fc3dc80c906d21c8c25484150872243c1ba83190e96488490c43198942005c18c40c98142076c2508023002e036403c86811612091433980c90202365a1d2c7af080e076c254802101ae10bc0fc81ed029a2a8c48e8b2312860e9449b43e392ae259a1d2c95107e2253a131c44f089619448c2874082a3198432989688143167413180a107c60e92050c151079e076c0fc9221014210fc48c985529cd05462ce826303b6008c1f183a50822539c0a883e3a442105a0a8c1510b3a098c0ed84a9094a0e941f181d50ee61dd491098550e5247aca7c8919158e0ba453b893f12a225244a3868f0b5a31820a8c449089607740ed81510487035c24a41518b3a07740a8916f0a7e076c0a8859d072203740ee82630952128427e83e303aa24f40ee82630b3a0f8c0ea877303b601fc8b7870f0046005c28483350a8e54cc12180c916f22fecb0b8c0c8a1348643b183e303a913f60ed807f0a110e462a481dc82a3167413181dd03b605440ea839103fe152c3db43918b3a098c0a88391041607541a783e2872307540ed81ed126505462ce826303ba076c25484a502a216c4a7387610eea13f41d281ed0bb24884c2a87290e4e53e41c88af118c22544345894a89fb488427e45b183b6112422580dd092905460ed84a9004221e40a8814d0e8607b427e83a48b3b11240ee844b092a07740ed807f0a8a142440045498892112c24a45478e1a113c2248023002e18bc31a877526e513f639187052431098e0ee81db12e613f428482630e81142600b801d0042112c19c8131b0d204c227ec7050faa2412226c6ff134e54143ab44178e461c14227844d082e1bba20dc1712379105e0119278882b0cdc331430596161124011801706090f8e48387ab13990e9627e87f103a90e461c889bd12c2257a1c8c39112b616b44ac43918b6216cc4d943198782029a182c23d0885098e38689a883bb0e944c881dd05be25d20eec319133a0e944c887d303aa098c3f787f10e0a26ac1f396ef089e113491098550eca1bbc39a8743131619c44bf81dd072214220eec1dd2b5224e2131c3a5063226744c887d303aa128418287f304c625f433d4263874a0c644ce89910fa6075418287f3089e1124131899f07c619844b243e38446194c4d04305a4420e944c88319133a1f4c0ea87d5060a26a21d2c319133a0e9420a922107c510561d289ab063226743dd81d50fc6240c3dd81d50fc61052050c0a103b51046174828887c71f644d481d50e0a1f344d140a185d202821d2c9a500e20e943ee890303b60bac250868129cd0e961f183a512c90f8e4d2807106321fa4111897d07c626821c8c39112e90c6618c8411082b268c227844b0cb246144d0441186320db420889a50fc24572208c319044626843a6897d07c7194c4cf431992ca23fc4d18319134a01c43ed83a58b92196c4d0431991fe268c0ed80230fc2075458989ab0f7a264410283690836218c1474305889e112c36c870d0e1220020edc30503aa076c20883e312460c643e790eb1262245c38285491352244419b81d3268e17fc5d24319860a075420889230f7a24d2182c3190cb20c1218cc1db07c61f84498430583b60f8c3eb85c9125d076e20889230046005c00e80212b9224940ed83e3074a1674493844f089a07543b787630632247c1a68415071e24841829889229e1bbc48b89350e521c8c49486f7126110561f181db0ec61dbc3bb8414874b076c1f184a9094224542d0870f125607543bb87630632247c1d28415a442151a18cc3e303b61d8c3b78777089e113418186ef066a54ca186c73f0e0a4c4a0edc0170942028c20883e3089e113418682d11246076c3918705125607543ea893524420f9c37798550eca1cd43a189210ce2247c1b1831905ee09dc37841db8046008400b801d2b92104449182d107c624c43e881d503b6247c181871113521fc20edc411124624c41ab87d107c6551447c916b082e228c48b8921311224540ed83a5082914267708509082919c61c788a31dc21426773887f0d4a5752186c4111246104449581d52dde0f8c227844d123648843b298550a121c44186892c8a13246c226841112560754b7783e3089e48843b28ecb30aa008c00b871d0ce21c14584830d048a14244b846719236113420881d52dde0f8c22792210eca3b2cc2a8023002e1fc44d4870d048a2504284865f12f114261d185090ce226124a0c987074625ea27ec4fd13261f344cb492b924a24aa499c941162d246e16f891a925b3b2c48d83911241249620887d31245151e0118021002e0074ae483e30952113c22684a513521bbc49a91eb0a8e3b9248ecaa31289246619a83410871241e3dd87b513712006227844d10fa1d0439385c90e1a455a3d5c7b50f9a26f22e4c44f08961eac324441187c6172439f87250822097c227844d2442) (ReplayFast.packedGroup 6 0x196c26b8bef09be52a434b85af05e61f647e5478d8f5e511425795730d7e573471547178056360469b93b70dfe1afcb0e88091b12360c3cb865a8e2316cc2ec86fda506095c93345b38b923aac37e8717179216cc01584bd1b0e09aca22895302aa057c623818b2ca63a2a37eceab0b9216cc2ec86ab1afa51140af8c4717523a2a331d3311b0116b62e48eab0cc616b438886fd276e2f2471388091f9a00f49d5965b02aa3a2c19d8fc709ae1cd62b185f72af11c46bd386bf1d6916b633185c90056087c75585ad002e12d42e4802b0bb23aac3c687350d0219fcbca97a70ece185c38886bf1f5d1e362ec84b50b92087c3c686810cfe1de431a861124cd1e362e48eab0dfa1c5a388c4572a3e221c12f865b26de1a5c12c82ee8cc717242ec8eab0e22198c7e093b7179220244068fcd112622ac35f963b2c3a3f3c31d97db1f8d198e01e84b1005612f491091bd146a1ee4340867f0fa21f6c33184df276e2024449865b26de52a4392873f094e135c28693fd18221404279959f0f191f6e9108b95276e5a144068b5d1c491f4633f8681005612f49108bf51c464edc13596850cc620244a98fbf2e2e137a3e1c5af29511ee651a803d237a12c438b8bc90b6600ac25e922117f24edc13586bf1012254c37f8fd11126062c26f961d2952177c7e4850d0bae1e5433f95cd0c424ff498293bb0f1b03cc0c147118b9200ac10f8eab0e2216b67d591450b5a115a388c5c90056087c2ec8eab097a12dc9ec86810cfe1c3431a860f25061e343d7866309be58742f687110f6f00ac1d647af8b62387a3c6c02b1f4e0eb47114735979200ac1d68fac8e2f2f2471447119f52117c7d74663802e012445388ab26de196c40684a709ae57bc39f806704be0bbc3ec82588b93198c2ec95ed0b911bfe45388ab112620348db45c98e5a198c45d85c88cc7172475586631aea1c5ca2284af0d7e3e2cbd395cd1f0605a47be46638b9257c438b803d09622f9c910867f237a5a140aa8f850cc61c747c146fda83a176232dc04921ea224c55f96952c7517262ec86fd0bb21cd437f85d91d561aac2e4865b09661c4232dc0491d661e343d7865b0ca6476c94c870a8f5f0124b1d88951132222440787aba55a1c2a3c6c4bd1b021afc5f58d8909be4cc45f4845f1a6d1e063cb859a8eaf4f6c02b46fd8dfa3dfa3a0caf30f011bfe2ec86ff0e6b1c5caf6872d8d561ad47e647178d6a3e1a37fc5d90dfe1c5c35586bf2bda5e9c7e847178d7e5e9c7c546ff896e176475586ff226a4e9406781550d561afc38b8fa71c3e3eb47d7845f1f521c762ad961d0bc2037a38bceab005a1c4633f861708ae1c2644388911126203cc2846ff897a3e0c7bf86ab0d7e2fac7c48f8b2c3a3e1422f8be91c311bf635595ed1f591bde2b194768de33b6c301844e8db3513476d46bb91561a2e406911c8ce709aca154671af4e3b6a331caf71d4519468fc978c8c931ad47cb4601ac3a3e522ecc6c31d491726014802d1af516ce5e48fc28b6353742d6d299276d167646b88868afb1aac7d64319802e12bc33f8681057e136c94198132d0a525c8b093fd06860cc419e85710631152ea28961c8a9305a493245478ec24cba289c55708961552284c6c31f1d13f6319975e860301e46648cd085ff0bfc18087f489530e343fb44a58e2e0d7c18e425384a64582250c0172ed9113e3b99742889b4a0472e41d3832e13340af90f6839f29cc0eb81d3039e29d2225c713248911260668a12882f1ad4825441589ea5612208c04b09924f2400193b887e315a4b1043e387660ebc51343a586be08dc5ec4391a3fe03921baca8d225a2d021adc0172ae90c660e18056862b0c140ab8f3e860b46bc74542638cb652fa111c05509a6124424241ff891e54820dfc3a708990286144914926e9005e13180a1002e06fc910985504461aac0ff4263921e0282121c7990d3d028600b84491dea1ad4050422988be5874817422780524b72111c017089212943c641ff802e112461641dd82ca187a0edc7290df90546355908482631b0c81440c98d6a41c2050c4491dde005e0ed8017072201fc0ee407d85ce5b1a038c5e12ff5008e25e975b289611c200bc02303ba005c2a28740802f028400b85130afa008c227844b0fe61fbc39680710c9a192419c8793243101c60a883e28047077405081db12e61284340830480434ec46a9401783ba008413180170142128422784490d0244fa010c53f002d00761ad81d911ed005e0ed8023082201c40ff807d07f2005c00e80210896468c21c833106ca04c2038c07d01921f7c03880a110ae02840ed81dd139625cc332896c8193089c06441d584a21a72064c0a101920c644d8894f0afe26ea064c07d019207fc0ea87dd085a028425484a10b3e088c13184a10892185c22193b1243622cc6ee4223845203240ff81dd014212a4250859f03b6112425280210486110c90d8075029a0c54111807f12761a72121c07d03fe07543ee8262845301f406481ff03aa10b43ee80a1095212842cf822904860c664d7899512890926850863f2195090e12190470d5a432a121c6b70d464122114c44f089619244e58659138d07561fc80a103aa180414a9197045225da0ffc0c90142076c25484a1040a07e42cf81ff085e10ac0ea80711362253c4dd857f1e261aec76941ff83b6)))) (q (q (ReplayFast.packedGroup 6 0x54baf8c7c94ff1b0c64f803501ae29dea138ed694eb117c76d4a73a84e3c4a4e7d033120a40ba4e6c9091db1272e25b8583307d27260b59224938f442c1328291101244043f2d0f504261f924e2d5ed1cf5270e8fc86ab211d1f6e910913701ce44dc05e82170fb527063618fd5276e33a24dfc6c31c7d26f615a8db1303926ee015818d04d6254a4dcc99d0d0526de3619030936b1ad481849b391764dbc26b8f4c93631aac865901329ba607cc2690c4935f5374c0f86ab0d865374822984d209126b636189ab8d6a392220bc4a3093e1b0ca6e981f2cce105a4d3c4bd08d6269c11349a9897a11ac11389a5134f514c5f58cac934b1b0cbe449a38d865d4a3c0c4d70f0126862358451092a266c36186ab121241224cfc6c319dd267622f894f0f05266e073913704fe602c5034999992e232c64849979c0a408c74f42ed854e29e20f1c277114e22c487a884721f20a9c176840703c604548fd801b00a2014c920823d22c22fb435041938d2a1faa0c8c56f2e51045e77b85ef00960244aee80232ff65fac45488a70e3e06440c9888921ea224c87c931d049a045c6574995805a2f924c9c0791a49264626d898f895a262a0bac56902ea52b24bdc97b19b125e64bc8d08931b0364935498b8ac612aa4c3c035151d2616019941e92d75e4c4b594e6881f103c76d840d1d95260e3b984b50d0125fe2f985e921a925f62f985e92035126e14f875502ce126a0b8c0d902e125ee71880791fa91b46a058ed682e305c436849799cbe01e48184977af2638ea4bac4d7124e25624b9c4510c32110c2aec495148d0736aee88a721ea43e4449963b049a1c7c25e94a91156203445488c328ae06440c9804b2fd602442f78447005653d49da82ff04d207342ae4721857e13fa236c71f0e4211b24b8c4d729f647aa4b6d41d192525ae8bf8d2e822f111c01695e92ace0bfc08b954692d3004ca194967abba00cc5d3496589ae24b44ac4961896e033c8e1495f89ea4eea207c409081d2576164828892b74f0c1cd495989ae53e488b84aa92af1d34b0c4093812650fa4aacd250d6233ba4a8d0150d623f6a113c2271d55253e26b89268a13089c284472dacaa3a2a113c22706031ad47584227844e0c0424985d90e5a00e4389c4af30d6498c38985010c420ad4144828b04ae5d52451d7a71b1121fe3b486808e5b1cb42498039244212bcc3592630e26140431086810d562fe437787612e65089e2ec88a32bda228c43f85d9044e03844a6c2b505120bcc178821b14fd089e11386b5199e17644518b5f0602488418c465d89ae19724a5c4d701324dbc408494987020a324a3c92d0ae925162e185cf0fe1040e974891e802f005c0814943802e5fda4a0c01725b524fe00b915a84ab005c12a493b802e309a088c017022124e600b983a820b005c0824937802e604a49ac017249d170600b85c09267005c9e84931802e4f82497c0172aed24b600b94969257005c8344929802e3002493c0172831249600b91129247005c8dd4921802e438a255c0170955009600b8024858b0dec162828a923f005cae684db30260b24b19828b05120e0410e82570dde1a842b5835a922b005c02784db30260b2492892df051e23de12b869c86031ad411388f70bb20c0448a8faa86030c04754487d8efe246a180c8f70bb20c0443e807927b237c435f8eb52ab21dd430b8bef30961c2a48ecc111f89246eba288a92eb6177cba149198d56361a48bc09b26b22042180c3010bb257b49ec490f912a222438548f790fe353a180cea911ee21fc1138d4f06023a8c48780790e2e0402180c22706012456667891180f2040238bd4dd1122206cc368716921f331c483cc2330d9241600b97948603241418080790d561874a6e93b1112255cc623881b303e6134c368ee4860312f41138cc719960a740b491a9113a178460b8c81199a2fa41804905998a3df47c1807902d2227470c48f98c2e4c449b748f790fe23dc17d88f911fe23bc481c02f270123fe3618d7691f30a741488d7691ef57447bd48ef8d863e3246bd74d0da61b8c97f487f90fe21f435a8035284e3ac2459c6c31c35228e113972a90ff176406c887d844e326a43cd2811f191686b24950f0ec645ec2d048638ee63b6a42bc6b51f5520069ac88a68b3b02cc16744558b3a11523fac33b114d1f8e3a985ed24722d12038c19700e11f6e36d87f68fa31aac7cc47b9806a060c8de47afb01a0a323c6d2d725451c4600b84b1302615942b393fd2509196e00b91f7096e604c09f926a8b93156c2f08588817b005c01d91492492085c47780bd017260ec01287490b6713c4ac445ad8c764a0a113c6b5044d13fe3939702844f17242ec8eab009212f491085ad044e16cc6c28bf70cb64edc9a5944526f63f344068fab02aa0a7445584ad24ce3b9c26f821d0bbe13fa2d9c2270b5a172475585b30e22591c602829d0e2f5e9cbb74711805612f469b93b704d62f24404880d12a6361c44988ab29524dbc26b8d830b5e5d6a2d9c2270b5a17242ec8eab0d561c4437e85b326f51c466c393b72506202431d96be8cb73614015804900c645fc0708e272d26204cc368ee70d5e235c7e78809085a5cc403345b3853a591c7d142278b5a3ac42e4802b0bb23aac25e80630b661c4407087170f1a4edc1358809044e254c37f86bf1126) (q (ReplayFast.packedGroup 6 0x2de635584b1160b3b1c4928ec296031b440b58b0127461aac35a8f1f0da205ac9698b018d6a2c04582803d0d863b5c368816b23792c160318b0496032c045b7c6d102d64eaa580c6d116021b0c5b74b018da205acbe291bd004e1b0c5808ce896df33cc8188fdf082e4e9a584cf131e4258744658f18960346f4aab80150c2e0a2422b82a729d51b4635a86d116021aac74f4b018da23a742358b01161201c2580c6d116012c269339647137b095c4de49978d563d124c1c6ab1db11c46355904c8da31ad44c18711132e1b0c03884b516121b446564b099612408c410880d112e4edcad68ec52bda3c7a5a7c6bf192d2bde48297a71a59260e388899700e22bdc51a89832f4e1afc7034983a66e4fb48118821101a1afc4c18cb1276e3b2257bc711132e01c457b8b4f283a2d7e3558e04969f4fb425a8961120a19fc6fc8c7d1c02185c4ca4af78e224fb44cb80712046208440688972b5a52fc31d8af71dee61446574af7ac8e26f2388c6c30e223b5a3edc6ab19e91c4636187db00e2265c57b92211d6e4a045d58c9f276e2f244048ed921ea1c448118df48fb71b0c76b87db132e2d7c89b80cb0d8601c46fa804b2fd61aac5a74b5f932e1b0c5a5807096b71aac7254b518c3a2f925a5cecd1d6e00cc355861d1db22f945a547db8d863b5c0388997160a4e7c0e587da969f3b645a5c9051da92c163618ecd160a327a4cbc46b132e089a591c5e71db5265e03881790d8612d44cb93a11dad265e03884b5237a005435ed647307d01c604f80710d7a1b0c9f78ed28d7b1ad404f8e9900e2027c35e83b71e251af6361846b0d7a089c038809f132d29ce35f8d26932f32a47608ed3276e28d459188088d7b271c03889970962027c35e940b1da5271e038899701ae00f404f8a72932f1ad44cb49b98d5641224cbc0712572027c4cb8e989367135c3d784aa932f01c401e84b1013e3b4c6548f1314ee0edca1391bd1dc63b0497480cd02aa442c6ff86b110120cec4e38f151e22185c4dc4071813e01c477848d7a84e005446b97b488931b0c816409f813e112435a8e9c889311244cb89b3146a11ac113809f30022d2635a8e02958f0dccc0e49b3932e4ae42244997813e01c406f462f8076085c3fb86d30dc618bc98340df8d6a3bd204fc44900e212f423593ed013e3a4c95c8a35044e514c45390f511262b1c02486ab1bde037c4cb97eb13652b1e23592b9044e28d4336922127da12dc63f8b5b00965facad68ac719822c1eb42867e81bf326474681cd1bdd027e22484b7097a11ac2af809f25724eac113815501bd1d6e3ad8c7c813f112425b807108d6027cafa8b07044e60046fc409f8abe112425b8071097a11ac5a48227013e037e2f780df28a52d2625b80db284e55bc9804b4782ee4eaa5a1c6b52ce529de0bb91bc939b117c67345b181ae44ba224c4490d861aac76c85b123f237d22d8c6c30d563b6474780711d9a1124b5a846b3002089c258803b274a18ac0aa817725d2294458f899d1da91126038846b0b6211241138a77139a3b345a18df4939b01c44e68e931bde2d0e2589820939b11ac25e822728a622a446185ef00e24ea427a92cb139929de25e9453115620343618eb7276e327a224c5b100e211243618ecd036e37d24e6c6b114ed1126b5b86c31d9a3adc64f8df5179211244e64a779dee48c46fc45b188d616c41139801160116c62d8803501ae1b0c35a8a76963f1fd4b0e45b180961aac25e86c31d6e3a3c64f8ed9005609ac88e89531012065c9b784d71da901c62358071044e16c458f8b431d322d1c6ff80cf226e1ad47894b47a046208435a880d112e61445664b43963e163259ec6c31c892cde1e48682964743d48118dfe963f16c42358071044e12f4a298beb163e2c8c35a8b35966a41949f68e02966b31f46568b33896e2c1a591c4bd28a6229c44990f50bde00ec23580a900965facc0095ad132e3a6c64c84d701b250bc0aa81e2963f11ac03885b1044e12f4a298beb10621b0c64f90651be920c625e880128a516c62d88831163e37fc35586b51e2a25847894b1f906216c403889a50d861afc25b8e451db6567c0c197e7134120c62d8846b00e2089c74c9023103e2224a6e8ec08b6311ac0388227097a514c4548beb111253747468c9d300200d46f997930196509a038c6b50b6201c458f95f51e251f8e06b913680e316c458f8b2301b644d4251849f25760554afa803b2a363b9c74e8b090abe00b402481cb00e21f8c4188f191e42177cabc945d10124d82591c0db25760554afa803b2a363b9c6568e9d20ca09dc2af8e030fc651747904b1f8b62539c9d28177162f12dc589c217307d2c2e3618ed695e31aac80a49858d863f6a2d8c98515e216c476287b71613507470145b181b612dc584941d0b6237ca584c02d28464c5a578caf113092c063618e8e95e32bc453f80cd16022c162d88eb69603018c228846b04da09fc57fc495140d2bc601686c3075a3ada53fc6c31be9261653f898515992bae33f984d26d92b3678993ed19512b1e65e93ed1ee52ab621b842b1dd5261653f898519324fb474e4985a442157c5568b97130a4fb47018ec529ba1aacc268f1e930b036c6568c9d18fa12dc9d1956f02aa32843f18cb108be32bc9868984955b2ab49f680791c0601c478c4aad81b632b4655942700e2) (ReplayFast.packedGroup 6 0x1d066a281b718e91b468178905206119464828dbc88eb135c02590f5112602c4a0a82a703161a7423a926e88df05a490a44158c2e1052067c609031102de4e68ce0814f29d46d1409fa60a1182038c071013e00ec237409f813e01c425a8741131a21dc46e80a7014a033cb7240a791ba21dc053846b0e8219443688227013e01c425e86ab17d62d7cb0180cf016e5bcc78d48dd90ee029c3a0809f00e212d44c686ab195e1aac312c02d075a3b1a053c741013e01c425a80a7019e0292053c87700e2027c31287410da2029c5af487780e2027cc1286d0814f15a425a887711ba2084a0a818b029a004c05348dd912e56b477b4877896a20c6c1180a68e8301c40b986d08ca3027c93f80708c4b01c401e846f896a4fd436841718a06480c30187410b4d027e04f81178d86260a04fc6c3013e01c43688569096a24dc6fa409f80e21b440b996b720aa1b0c03886d102e65adc9d2846b013e045c5a58226822f5adc36880710d8605cc2b480bda70e168a04fc0710da205cc2b480a922824a540734071813e1ad405e8063159a02f404f807129ce12dcc108b3c80e302f40388171007602a408b93a508de16c610b9149249205041c2802500a60b3a237c46b017a01c408b8171077300ec20d93a5226e085c8a4924905860504012806f00da60dc903836326e502f635a8071013e05c423580bd03c6089c7899137096e0ee40678dfe8773012cbf58b9b0f0d02f69108071013e05c401d846b0772125408b9137274a106c0b589a1133630bc05e43b98d6a01c404f817109625eac9848f1283c7036c2374117934a027e0b8803b097a11ac08b8063077250bc06c93ed0146055424f809f0d6a05ac11385ef28a6229c4498b352b5a078c78f43b98d6a488408b8171007612f4235809f20ca16c411394531152229c43b90f50c4a380c6fa8b93083637dc20493a502aa12dc01d82172292492400b83b88c4b12f432843b987f659b41dc45b182e2045c06b809f08df05ac95d411788de05c425e846b0b621ad431282270bde137c04f88a721ea224c41889a717d612dc59a88dd2b5a32ac4928116906320c477a8b331bf120c625e85ef09be229c44990f511ba56b408b8ef517223bca312c17101b64aec0b589c68b6311bc0b884bd08d61ad491085b1044e17bc26f8625133220c4a738beb226e2d6405e4831a442270c89b8bb1017918962d886b508de05c405480e7226e26a44db45b18d6a05c404f816b274a2c2a237c46b0d6a11bc2d88227096205c404f97ab10624c2491084b130422e7424992cb0a024384b5d86248eb71404279465180964d6a237c6b502e2194404f8a3509625eac25e846b2572089c2f784df114e224c23595ed261211bc3ad46518d6a12c40b8809f12ae5eac328499981ce44dc5d546518ca24c24bb549778f3e1a7a4abc16b27e1254635a8e7882e3255c0b88951283a37fa4abc58d02e3254436884bd08d6255c4bb89ad1332089c2f79453115222ac444880d29ba4edca0e8c8927da05c45728e5f093639324ccc9ad12ee255c4a886d102d6589c368816b2746483c70180db0da205ac90789c122421a94448888b0d72203c455975b2c3a177c104811521de266464a4209841208440d384371d052706368920f1bf126b64bb895712a21b4425e846b135a089ca298df300f22dba4d6d20f1be525de4ab89510da211ac4bb89c1135a089c580943129cd2c0625e945311522224a6e89be935b483cbe289ac938325dc36884bd08d62c04907822728a622a44558889101a53744e04b018d6a25dc3688bab0d8612dc6428b5b124a2eba4bbcb010d6a25dca188df296031b4425e846b1602483c113945316df32745f58eba92db232c723495792a21ad45d38b6f12ae4fb403c8e0292af12f423586d116fa089ca2988ab101a4edc45488c3007a12c44b691bd284e055406796e5124a1a044ab8c9096fb05ac06d914096df1ad44a88b6f16fa50c453f4b7dacea380a5b7cba70d6a488401e84b112a21b4425e846b16de089ca2988ab101a4edc63e8cad08361b0c76581670fb62d8c492893719e215c42b98b7d2a552ebe9db880d0d8622acb0e8e4697571b0c7244ba78d6a00f44a88b791be6033ca138ec4971b1b0c7ef4b7da7fa4b225bcc6c31d6d2c063618e2c92a31b442358b01044e1ad45bc8b8d136212dc5d58951174e2df24a8c951135e40b4a049084975711ac58086b516f2089c5c689b1096e012c36889252fd63c424d8c9b121052e4625b8924971b1aac5c88b8d022e4fb478f4b8d972212f4a2988a7112652fc31d90f521f20a9c454888900961aacbf586d1171a0734a6e8bab096e24949f68d069757422434d87970d7e42425c8c4bd28a622a444486ab17223b1ca6e8ef6972312f4a2988a7112652fc31d90f521f20a9c454888900961aacbf586d1171a53745c884b7124a2e96361902e97234ebc8444b8d80965fac3688ec5096e2c125bcc6b516f22e345c88ba5174f3c545e48acc974b2de45c886ab0d8641225c8cb7909621b445c88b9b924a3c425cac6c320892e462358b012d1e089a5c6cb791d812df602597eb0d564044492901496f31ad42358b01044e012c36897eb0d562de40e68b7d171a2e3e78f93ed195d2e36235822716f207342588b8d27da24946554b8d924a3c625bec6ab2aa212c436189251da9))) (q (ReplayFast.packedGroup 6 0x221c445815521ea22aca0a927709bd18f6025802f097a026423ac8110fca510220bc2b524ce60741798257084210dc894869b09ae1d1c3d24209845203fc01786ab097a11ac1048227288e105c03c8d050c3a5cb49d84417897a00bc2358227288e396c73d861d2762055cab996551c29082611480ff24421aac2358209092a105c23a863d0c3a4ec40af816919320434b2a8c868c7b043464444759a0a323c30e80d52506291c3759160882f342c64a8d2529ba2e5c4458b5d1a55082625e802f00f2049c06e8315082e1afc23a94dd0c3a222c9d888ab02aa057c0b484df2c3a177c10482110856383223ace630c1210dc1088155012e204c454961d2e4e397220bc4bd1cb6537430e889111164ec440d88ab02aa1afcc3684df1cfa39442ef842d04210c5603c8e04845303fc25e86c3005e1aac2358229082e089c18a847519de33d431e8cf108be168a31ec04b005e12f42f0961d03a6469c4538cb5053a43d4765964b21f111d636186ab092600e409395512d6e12bcc3592630a0211d425e86c3244200bc04c91a710221afc2ef90f511263b6cb4e90f9297e4ff4153863b0f261a6a23ac29d1d9657342d14417a88e3b4a18ac22908a203fc36186b50d5611ac53a8acd102622a435f8edb062a33bc67a8c852c3a597c6784315895e06dc2498e451c96498cb0e87811c8d08a607f84bd0d8600bc355846b062a08a414e8ecb0c7a511c113841708ea5374bfe981f196a5bd4678463d935e40b223ac4bd0d8608a414e8ecb024e105ca6e889d110e222c0aa90f511561afca0a84df1db6062c2ef94ce882f1b0c8198a35205a204440990f5112622a4a0a931d0d7e58740c5850d1db6513c81742298d8600bc04c88130d7e53dc4548edb206608a481643158d8611ac20b831508ea33d464284db0a230b2447b895c862b12f4361829d1d9600bc038846b044e1394a23902d1c8a0b2430e957b062a4ec2272d0491e4a40ca23ac6c308ea4e343618e451c7e537430e888b276222ac0af86bf2c3a382c4b68eda88eb392c8249033272253748d5904c882f12f4361802f08d602648d3881511165374674902d1c7e17bc2f08227272240ba07fc6b50d5611ac20b80ff250212b4281847500961394288829d2b961576168845d19fe499c00a986a8a23488401784bd0132510435f821324ce1442272d281195911d607f8503095a4a0420b9221005e1aac235847509ca0a742ae82270c7a19ac04b881311521afcb018af70a2119ae0aa8157193215a42d389370efe33fa31ed5cb190d157630296bd190e24a467f44e5895a488401784bd0132204435f889309ca144448282bf2506136c49b94f90d3e18ec2b3944d08e21e94020840515e914469408b6d289a34ca272d28116aa513464b4475a5021ad464986fd1a5d1136933824d84ae44a207fc41701fe0a7412680a9089a040443e891b0d7e51b2226c24d01fe0a7420b86b50d56113425986bf0d02591ca36444d805e11ac4a5908f1dce59548f18f4f2772089a126c0ff053a105c01786b5097a11ac1268227089a537430e888b17ca22ac35f84df0bbe11d4080807911d511361688979089a01e44d6444d8966572c67b424d81fe0a7420b86ab0c0a093430e86bf089a11d643e844f1dd511362358101088601e406a855c849b273403c810d1a1503fe20b82d1005e1ad4355808f097a111c2358099234e204440a86bf21ea224c44594dd089a43e4a0a931d297e09342d783ef01fe18f4155885310a222f428886cd09ca19ac413444d85a225e423a82270bd211346448d0b1a1a2fa4683444d80f211347308e6309ae1e5c2cd959c88eb11d46448d0b1a1a4a0cace8253254111d603c97a71cc5105e35a84172502488436186bf16c61b646794417805e1ad4355846b139e012c23a82272fd64ee43688293053a3b2c4e389a5082d271e0ba8f388da3012cbf5802f0d6a026436194f70da240ca23ac6ab139e1ad423a8293053a3b2c4e394dd10fa607c20bd04f082e24ac8254475805e12f404c91a710221b0ca7b90f5112640cca0a931d08ea16bc81749cf88d62ccc11389cf05260a74a738ecb096626943bf90331c7e1a0c26d97a7120a24dc16291e905922bbc59ad1610d41273e01784bd234e1b0c2f494e7134a273a599d22108d618145998293053a539c76584b310fa5af48198c131c7e141448f4b338c0a48840178099102a1b0c35f888b29ce3b6ca6e87732066304c6748e3f271e10d48e24b0181ba2b9609397d0959b56f451a8df5036e327a53ace49036e33ca51ad5bd1d99273672691e31911271e3028ecb1d9a4a0428196bd19e51e563ca87612a51270e00d926692d7135c9b747c3a1ea224c3e1941491d725ac69497271a6121a671b807919bd1a265d48c988d0f4884475457b811e12f422396931026025c2bd88690d121a1c87c918d2abd270606a8bbd2ebe0acc00d82f3018a03042158bef03464e4a4dbd82308c526b6b238e4c870f0e1c145494b805e12f468482a11fd61a948d388111a1643d4449894b282a4c742d78d0693533be435785e72115269e1d38a2c88ab01c4aaa845f09ea11546d349a5897a246c3bf87731d963b6c14e9746934301c4c0f984d1bcd266e3048a44933301c4c0f984d1bc5263667997a1208d255e3b087ea91bb4e34113432591360c9243bd1a52c39) (q (ReplayFast.packedGroup 6 0x48a2375d2811a790c5605b8071062a1ad463b80b700e21bac03c8d4700961aac6f484bd08d61afc6f586f1044e57f4a2c90632fd6062c6b995911bc51bc603880b70d7e37ac37580791a8e4884bae818b282a207c87a8889114e5374b0e8dbf309e378a375c0b700e2369236acc7900f23522368c8850dee062c28697cf28290c56a7380b700e21ad463b8ddd00f20c546a386ab29ba26646f446899b424a046cd431598ee4a046df428589660ad433f82890d025e9c3868257043a110a114c4af124906760d191f481fb0aac41f819c816f1aac07e80b70052511418a822902be0a1425786ff2c3a16865828e8c84530c5405b80fd0452168476046418d7e405a2d0c4af288a11acae58eb902ba058c113960b1d1908a618a80b7288a48840aa80fd0c8208a435a86bf2026303480f84ad0c06168490186d50cd75474933464181fa1aac35a901c862b02dca22802901fa12f418a86ff09be15fc75d863d8e12534a2aec6170e121c2a18ac4bd01fa0a1435f80b700521bfc26f85df1d763b042278ec8850b03f4124c6b51d8902de07e86ab016e4884124828519ca1ad467184af0d0219fc38686210d7e339cae68cd702d225d438e8ce0850b0c5403c80b70072124c12480fd0d561afc14284af30d613d47638df31d92573422f8eb91d8605a4a9542858d7e1ad403c849308d6407471d901f0096117c80c85e12fd6089c06e899a849302dc91080fd04922d8466f86b50d7e338ca268ce6849303f405b92811d8103fe3618cd4816f03f423580ff062a157435a828504923c94113863d113a05540b486bf0c82335c67380b72ab21936c0f86170e1519062d48ec88c7b043420b8c8284930c5407f80fd0aba0924235886919be012c44e81550d7e405c22f90112fd6089c2d4c6090b51157618a82d1049203fc07e846b12f63fc466c804b0d7e3fe422f8ff32fd6587411388a707bf5b84bae431581fa2de2124c6bf01fa092435a8285062a246c3b98ec8862b03f475d42859fea2444671424984521afc07e86c30de23f52114c0fd0d6a2e3207fd28901fb1aac25e86b524421b0c07e937b288a4edc14e8155101620244068813112622ac35f955f09be18ec07f8315045209242579283050a1a0433f86270c420f7cae68443856a60744b28db487bf12bc03884bd1546249477285e10f863942124c6ab01fa03fc11486b5097a1b0c9bd829d288a05549db880b1026203445586bf062a137c2ef88091126557c31d8ee704923c4cbd8961d2252595426b8f728493480c253912884531ad425e937b053a51140aa93b71016204c40688ab0d7e137c2ef88091126557c23582291dd212bc35f95cd1e4508a677390d704520924a3897b12c3a089c7bb96f521a10c5625e84df0bbe3b2c76d82290412018c2359047131a5ec4b0e82271e865bd482542298eee6212104c4af2b9903fe25e80fd276e203445584df0bbe202444994a90a1a09acaaf86530c761afc4058813288a05549bd829d00924d2c03186c30d6a4884355807108d6125407f820904524a0c6fc936f0f8625ac24f88eb21190a16bd396471dd508a62218ae324ce616cc304209a11e415c84995cd2c8e52bc84297b11ea103fe13f896f2066304c8188edb140e2a34ae680e901c61cc424f91e905920b148dc805681fb12f401786b50d5611ac07f822904120c5402580fd044e5faca2386bf050a0f7c24980390e26431422f90cc850b1ad486590cf095e18f4ae6829d20c103f607e8229062a11ac07f8209050a0f7c32084af24421aac15a863d0cfe0a24c0e8681053a189c31082570e86259434d872510ca4c14ae6855c8c83012c35a84bd056a1904694921d2ee1190601785e103a6469c3688cbe87bf1ad4910846b1a462dac15a863d095e0a24340867f053a095cb428cfb0d365cf41de428593862c0207ec31504121ad435580fd1a5e12bc31e829d19fe573408ec6bf1a6503f63558315179a072c0258209045203fc35a9221005e11ac24980391602049c06e95b111aa01444e9828514921c7c320864d0cd661ac28084a50a4a28b4521835101fa0474414880507be2f3c343466b9602006c8688c6503a61a1c82f8f768c9b2c0400d8c5f0d0e0ac41444315841208a407f86b5244200bc35584bd08d60c5411394470c9a19ac6478d2316d60c62335c0791bfd19364c98e7a862b082411480ff0d6a488401786ab097a11ac18a866b0c9a1a2425782b5138219fc144981d0d022d54b4282570e9a324434d8add07fe0ef4b7146898d6a0434649464d991e348c06a8b9709b64a0c87686eb26d219340d198088cd712f435580ff04520c54235841781ba105a18ad221005e0c5464a8d25172e34ac2f0961d234e22a414e881319fe5e943444209845203fc25e802f0d6a1aac2358209009619ac11397eb2772511c4d887e5056a18f4144828b053a095c894869b093e135c47588648fcb42147b790c7113a15bc0aa8163295a4182335c209015208a407f86ab097a19ac3f2885129ba040444388911116607c9b7881b1156613424f986d09be348460d88ebab9a3b92428c6b508d6342415a863d05120a7412b8cf722521a6cb9e84d7077a2fba3f2cd0b1a4a537444e97fd303e05a464c8d2b2dea33fa335c20904521aac235812701ba19ac20b8ef68da30a74366d6551dcd19ae25e94dd113a) (ReplayFast.packedGroup 6 0x25522aec87d0aba131e0e684c72ac6029a2aec87d11aa539c47b855d122319f43ba85be8abb15740e648f78d5e32a246ac0a7039a1abc0af88d511ba18f62bf863c91bb12f45f5975a91ab558c64c4885a9fa15fc8d4487d900a0734a2288698d5e218e3618ce890a351140e6483f839a52944088815101a50ec9d84805839a52944088815101a4ec4357943b10031b0c64f47e581e224ca3e1c4ad12491d061be874a8d5f1ad405b42ed839a246c35886af10c502de355922105da02dc78f84a905d902de05394490e8202dc2548ef7014e09dc01b81cd08d621f448d87790f2a089c06e930b003608f40e2958a8f2b058c7744741816e12a40e6846b0e3e089c06e80a704ee073435f8bc328ba5c2238fc1651e2902de03c81cd095202dc38f889d1ded1c7e0e68e6112361afc3b98e88816f12a40e680a70e3e22748428801016d1c7e03c81cd014e11ac7308e7b1e4a1afc11396eb1d1102de61a846b016e57f411342ed85da2c2ca2480a68e2705a476e42ed8c9a0bb4a7381cd12361dcc2df42ed85da19363618ecc85db0bb458595510d863b4c2d181cd113a05a4765845f2ab2193476a44e5b03e1c2a176c46b09ca089c17695508e131b0c81942eda71a29fa171c1cb2b2610240c582ed05c513960e687090d861392384c0a70d861c248fc8e3e8e131b0c0e68f251da50be625982f88da31afc6a546878d56352232ec6c31b45161692c8539264112a6af680a688ab4c143cd902487d3124c95e41cd8cba029caf681cc87bf17842c243238d8636820e6c6ab07bd02de053803701ba09dc98591d52b15029e03880a7016e35420d2c6c31b15029e05b8071034a1ad45e483e9064607340538de91bc6377436886fe814f073419180a7034a4edc40490f507d243e415384bd1126557c31d9221016e01c423584550d3a135c1428dda88ab06945e480b700e2319c03881a5276e202c44494dd179202dc6e084af039a4dc46ef41cd864606949db880921ea0fa487c82a710162224a6e84bd112652a4286955f0c761ad491080b700e21afc0e6869b12d61c946f18dbd1bce12bc3c9869d2b9a129c772867f0c4211549fe41cd834a4edc25e83e908d6073411386bf0646029c404880b1112537444994a90a1a1ad49108bc9016e01c46f48b8b1b8237b46f284af0f2a57346d9867f0c424ff4a0b8455a60a13cc00f80f309510c8e0d293b710120fa425e880d11561f0c26f40a788aa0c8c05383e888ab0694031827f04d601c41f480a901c64edc40688ab101202dc25e961d0d7e1f0c34343e98e1211541f481a5276e12f440488932abe18ec05b8071250650a46a2470988aa0fa40d293b710162224a6e84bd1012224caaf863b101a22ac35a9221016e01c4b0e86bf0e124a0c6a34709a506350c5b98d3d289a352a22ac6b5016e01c422a8da48dff1afc6f546d99bce24146f046878d8628246d086031db511560d293b710162224a6e80b700e21b5422a9221016e01c436186bf1b422dec36c445587d2069425e93b71012224ca54850d101a22ac05b807108d6577435f961d0d86089c76d8da31a7606bca2743e9834a2f2405b80711a9201c40d28bc9016e4edc405888929ba37045c586b51bd248841f486bf1bbe51346f643e9864606949db880d115648845e480b700e211acaee961d044e2e5c6f24323816e06945e480710dfd040eb3f81031229069603881a5016e31aa18acbe9036f1afc63d41a588aa0c540db832307d21a1c38480390aee488405b807108d6124c378986b0c421afc0d282272bfa229c87a889326de43e4a5f84d7054e18ec5c38de7264e1a6a0d2c4af092623545c381a51bcd1c2634383e9014e06da343c3e9036e012c23597eb044e105c05b865d80e254021f4c6ab016e0f7e0388d62864706dc22a80b700e212f41f4868707be0c8c26f865d1b790f7e0538455016e01c423585ed0bde1c2411394dd110e0f7c4d040a78d7e02dc03886c3014d1c266de845f1b851a1e22a81b707d2012c23585e12fd6089c20b8323016e01c436a43e98d5602dc038846b1b82537430e83230e12221c4b386bf0bbe43d411396dd1bd906de22a8315016e01c425e846b0d0e0fa438f8039095e4884249986b09ea06dc26f88a911861d0449b871327d51d065b984fb1a8906de37885ed0bde089c0db87410f02352a38fc71f00f234d238fc039092661ac27a952b2a1a1c4e2bb9221036e136c03a8b7507ed0fa63438455244202dc038846b0e261c7c03c8d3d1a8a187419184d712ce1afc2ef82271a96049c90e8797255e0fa421b869903561fc439898748e3f1c4c22a80b700e211ac38f82270bde0c8c36a471f816e01c43618d3b2722368a389c455016e01c42f083231a7a01e436ac6c31b351a1e05b80710e121aac36a43238646537222ac315016e01c422a8c73244211ac3438285016e115403886898d8631b2343c07108aa02dc3558c7888ab02dc0388d5d08d61aac3898315244202dc0388455050a358a0d2c6872eba16a4ae681a5030d115635f86c3016e01c43448edb0066537422a981f1b45040e25781028e270c5491080b700e211ac38980791a861aac1428d488e3b2f946a24713862a488405b807108d61c2436186bf1b422dec69d8edb0d1212ccadb80330c3a368c5f288dc8e1302dc03886ab0dff1b0c6d346f1895e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c0b4809b102243d4a0a818b004643e48fe82a7095e012c37886270c4225d45dd8f0907964ce474b4475804648843088267052656f440890f521f20a9c1448213002a212c30b84690de21d9cb1240a7804e144405482d1014e44dc23a944901cd11d601f92e90c562d1c98340a78a22008c1f585f50e72009e0118f070a22009c1f580a70096132401186dd1fde00bc14984752b791b769c2861180463afa053c511004e0fac01180a70beb3b8414b8169122d029e288802707d6008c8a482a721f2207c40995631dde529c74b40278e761444168802308d617d424a827f0656009c770955715a2185c1488fef014e33722fac0350e7612dc2fa92212aae509c8de868117421c3431a8b9901421e0c36e860f0c221fdc00b814112160094398806d00de2a322fac4b7237a19fc34083c90be9009e05482d100460cac235849504fe281c0738a77004e005414482a721f220844069243194d1cee89b93a5007612dc28880a905a21cec0738a770ef305ac589473b896e1a049d2846b2292492416383b9167d144633682ed00461ea439d88050a221de2402c02308d600e424986f130d614046fe84af09b624dcbc294f90b361d14a0b93ff0ae91cee011866d05da1ea439d851189b611ac28847a9804647e46fe4103807212bc08147799c6a4cfc6464767a67a2da239dce590e274e1471a46d78d8241fa358d16724091abe5d0864c84b7179412d4671ad0a53b4255464db01215d436b86348c7b57349b945fbb01212aa2d2c865249115fe39f87d70f0515ee3eb93468abb1b046ec42ed85da0b4a272c6c11ce9131e30e8672888f4ffc25542ed888e0bb225ec66514d912a6be18eca881f3b84207969b1f21111e22383ea88db282c32f8a0e86570cac676826719b9111e23581cc87d7008c6ad432b84da09ac7ec431984da295217fd283021a1c9c18c42ed80463c2a169c0231bf9098e016942108ad073625b893709b60b2491089092cfe257448f957b0036095c36b86d30aea49442e786a0822f0cf48b088b8814f00b495f924280e33754aac8dd880471ad403880232ed5019635586bf21ad008e01180a7266e01943c340718046029c45d95ed161501960e680710052008c05384bd04c6045c169885100ca05a426f857b0bda1ad478f8ee91e4618acaac41178d6a045c16881cd05da05a40aa826308d601c425e9473044e008c35780a72ed6496499084af08ba14e42a0842b042203545af4117822e098e35a81cd00e212f413182d300ca137c2f680292f4a11aca3982270aee008c05388bb16123a72176c85100e1098e131846b00e212f40e69473044e008c05388bb10a2380c0af90ed03463a72131c0a7004622ec585407180e212a417641518d8633c2038c6af0f51008e35a802304c601c41698151039a47c417f9031014e1aacaf6908e85ff0b7416a8247103a43e2169c1cd009212f4a21415182a201c40e68263005212f4235919b02aa019426f9469044e0fac1698023014e1aac35f885a85a70544047c6c3011b1afc3384065839a47c40148049011e12f422388a7115643d444982ff101a43e4a0a846d23b60194169824b01f60fbc1ac832b0d562152038c1cd04c6012425e94430046098c0e680a72336131c27280712382397a038c4bd0afe137c2ef8151096605540118263039a029c03884bd08d62c6c046856910121694449877329521434af6855d044e37e42fd89a88aff22ac406808d84c601240e6802900ca04548ed825f02aa008c0a880a700e211ac58d857f044e37e404681a301aa004c00f820708624dca2bfc023039a15760b18edc89cb13940118ef489cb591c0a844c78c9a008e13184c709ca0734053976904c60734444870b0c2e01240a884b32b0e4a7c2ef865300451396a738263039a131c444870b0c2e4de40a844c790162254c284263898e098c35780a72bda18fa263c6af10c6098e0e682630152131c08086af1345131e0e6826302a21abc48d84b30ee61aac65781cd00621abc33f8aeb0c2e1afc2728d2c85db1abc4004263839a1abc13194e711b212a45e5426382a2098c17686af014e1aac8e08c9485db073448d87790ee61d9c91084b30d5e029c33f862330ca2d3a131c1510d5e098c36182ed19e9098e35780a70d8647e46424151898e15742bf826302a2029caf6855d0afe131c2248263839a12f413182472a3e2024329873a84c707341318661121d16363558ef6898f16342bf88510c7a131a2c6c1cd0afe214431e87128aff23dc2ae86af0afe163431fc6ab1a151636357857f014e1b0caf68ce8829b224ca5f863b21ea50540c590f9054e4dbc34d84a726222fbc392873f017e05322bfc1cd113a15fc87a90f9054e4524053457f839a221c45394d30afe5d6a2aec58d1bf218fc2ae464f8d6a34222c6c55d014e163431f86ab138918fe8e080a68b1b163431ec8dd039a18f441f458d8b1a1abc63e458d839a15742c686af02be32642358f25044e03540d1810d092a0adc3278a490c7e1abc657458da4420734a528813115258742358f25044e1abc3558c7d021a2e5c695455d814e16342ae902d1cb61ac48fc90848abb07342ae880502d20bea402c85110d2163643e88050aba16340e684bd02d2221446e8ecb05ba15fc123929929a521f6402855d039a1abc053887d02d2328243ecc8f23f2) (q (ReplayFast.packedGroup 6 0x29c910846b050a009a0a6c14d1fde3e04a5e900687970ef433e43af8bd655fa06bc4c900960f2a065c02f1d7d029e06580a7004e00ec547965b162d029e05383ea8197009c053802308d612cc06b86cb0ad224dc6a080cb075d1b2e06b80a700461b2c6cf817d1c851b2e05380d70d961bcc0118dfd02fb0b240be89088de712cc0118d411b2231c4015892b1ba6490c26288091126557c31d84db05921a72365c0d7014e008c365843f806a2a3c77084b3125649b4a188e211c6a384c0e08e732f4e063c148843e8d97008c2358d4109b612cc48a82c92b9a0c84b1991e9125e2cd21d7c173096602941d780e681af008c06b8ed082f300d45478ee124da117cbd387a881af02a425980a7004611ac06b892502f209fc19586f302e60ebc073914115fd0ebe0b9832b04fe15a425986052922582cadd85050d963b8418f8ad715020ebc40246f380460cac13f80a908d636446e98c7101c600ac57f960b2a8635fa0bcc3eb006a60a206bc4b31256008c379832b04fe02a40bc81c101ce27cc11280d682f3008c784846b0de6008c195827f014e05e438993ab092a2a0442486fb002a591c77083b52e9a2ba2424c46b00461c4c195827f01522016bf4849515a11c4e0118d9118e235b49db881d15f51bce259892b0152029c01186f303821c4c8048f631ba63edc01a818d151e3b84148845e8e27008c05386f3044a505441188450e265e9c42887a985223ccc7c0900f02b25962389c023014e1bcc11280a903821c4c4c380a901ca27d2389c023014e1bcc1129415103e212441a80a903824a04389845f806a117c8de47139b2235b46dc8f291afe441c00593cc8de749b46ad417982f2356a21fc40f087e2af222fc035284e5e9c8cc840f157908960ca822485a7057474b40a7900a009c169845f0c0a4a0405384b300461c4cbcb816f28f256ec27a8ee1052e19fc30b93410de630b2389c45f004e12cc10b86bc8c231b04787445f90aa117c16980a7100a009c01192811dde1c4c02580230f520a4c14b8ee10efe05d4ba2881f0c211c4e01187128f532b1430284b30f5251e427a94fc8f53012c40a888b102243d401194dd0c233ccc99c900889cb185cace445f900a4e34169c805004e0b4c01192811ddd0b4e05395d108be184401380a700460b4c770829702c622dc9d886172b3a1392169c1750062008c16993b91d2d117e05395d10c22009c053885b004600c425988631dc20a5c562881121ea117c4928e7327360a9c3d4445f8046009c482845f1ce5218e0ba8031120a39cc9dc8f628c23216c8fc861090b74e140534855920a009a428d6471dc120160118ed1100a0a4c48180270046215404a885101d22014149821f004e11ac132827f15fe012425980230a06476c40588132f5a519c3bf96391d2e055c7564851900a0a4c48180270046214442acd0316ce2da4a2686c11a3d214640280270c0a2144281960b2d7a008c770802f24ae202c40997a31d2d21460118eee900b008c6538027100a009c0118eef266e3afa41fc9892a7520160119257267a202c14b97450efe3b823d5cbbb176e1bba3d4d149201119c644d84728cb7314c83c465782da52b230fc5e31bb114466fe92311ab511ce26d818b017661142dd40cb9bfa356c065865a804f008c0138f06881700a40e9425baf4a51bc745414db0da11ca06bc4c9004634647b1900913763eda013c25b0046035c0a688bb0816009c75f8ca71d2e09acb6b402788160534013825b014e22ec0118ebf194e301414e8473acaa3b82205c027014e11ac20b80d704b6102c0118ead08223a5a205c14d01ae096c45d84af0096132401189251d7e56cc7568f09005e187a12dc14d01ae008c12d840b08e64ae46ad4473917612bc0118ebf0cfe008c756802308d612bc0548bbb1ab611cc01e84d70ce111ce6538f0900562bb222fc04b00464ef48118f62829b11cc22f80d700463bbc02580230062329c288865702aa057c74b814d1012221c3d5447388be096c06b846b082e008c2398eee8e7759547a44473804656cca5293b111f2204222fc25b2442035c205802308e6117c39d8db9096e57d49d180db0ecf05ac46b473b8046144401195f51ab5117e0118d5b096e19fc34086170e1a267422f8eee88e70fac239873982ee4e8a239c02308e63bbc01185119d7e1edc65344738046356c25b887f0cfe3bbc30b86290c46256422fcf09194e258c756440b80464fb46ad43cb831a1e3217fc4af0cfd035e06b9221004611ac12d82ff1bf90bb6b2a8e1284b7009c05340d78cda0bb401180d71dc205a412d8b3b012e20544458eef29ba3afa12dc0272bda029a06bc0270cda0bb405380231bfa3bbc03c8ca70092035c9a58ebe81af19b4176802308d637f4777810d00f24a0c01895b3092a329c31d809711be4ec40248811102a13d430b8893101a55645eb867d08e643bc8ae94f2814f008c768402780463c1c01383cb007a509c8de80a70a2202a4168802301ae09fc19586dd01ce3b840b581e503f23afc1488abb159e102c74b8f0f032e117c78440d7804e0f2c01e91bd02aa509c25785110046035c39c8ee103062494756825b1e111ce63788621259648842578bbb10fe4c1236eca7701ce509a2fac2890cfe084c9f44475a43a3c221e5c51107d6029c013802308ea3b8414b933d194e) (ReplayFast.packedGroup 6 0x21f41c384771296591c497494b89863fcc79881952c06055ca58492f88ee24bc40988a92c061afcbd3908c925f00bcc36977f012d21f60a5890509fe052c121887d2c8e052a43ec47710fa4a046b481591b5121f623b92811ad236f46d4818d067621041d797a71b85090e0a5813125023aa20a5c4ff281a090c0a581310b0e21f4018892f1c6e2d4473b492f806252f440a8813111622a497b8e3890fb04c40a582430b0e34e41fb8d448b0f386471196a91c49090e27f940d029604c41c38d3d1c3e38c472d8e5d005e12fca23414b89fe50342c3814b048612ec43e84c3026224bc80881952c065b4ca58492f80621b0c30e8be527622a24b2a904490fb13fca06814b0b0e090c25d887d1152580c77290111203058c586487d90262224a5294dd02c63f9225dcd931bb60fde0198b508487052c2c384ff2e6a134c24895fd1152229c444960929ba36520a5c587244213fc098814b0cc6503412190811b763fc4118802f032a130c87b80050d86552c81696551e95090e26184d300aa1244895850d0a3a090c0b28f9f1fe600bca3788110d8643d4878902f120259547a6424380aa44ac28684d330ba18dc26192211b7a065450f88d30d7e20943618dc32a2a366c15382430975052e27f940d0b0e130c0a58d5d070e414c8408ff1053a17a401791a6870f13fc02a849122561474269985d0dce488409884af2c0e4c1429592e32fca0394173838711f9052e2c3922109fe134c02a81310bde24bc248912b30ba143443e81651f3e3fcc257960707ee149c0c481c102963cda43ec87d1b1d24be2c384c3125e00bca23492f8b0e17bc91084ff09a601540988491225621f46de9609114e580a43ec49130ba12bcb0383f70a4e04bc0c481c1029629f40ca8d708b0f13fca0685868e5b134c01c848f30ba13ea2c3c1310986488427f892f0b0e1cb47c180330d864bdc7c9888b0d7e22ac7e284df085a1dd42ef84910a151cb62c3892f02621cb46ba8f850062587445495d1102621f47bd472d8b0e24bc098894b00661b0c30e92f72762222c0af88ab1d165874b2a8f948b0f4884497866302623dfc2c38fa68cc7198c27f4587826213fc49792210b0e00bc3318fa90462025c40886c306761cb47c6487dacaa096a331c4d30922617443e4587a442134c6bd8d830cc62ddc49480750b0d24be098922109fe134c4978be71f0635d47c28f7d0bc205a42c38f7f10ee52922c3c55b095e581c49484f51d1658442c3492f826224bc019896312b23e724b1c03312c625047724963920e252a497c13109fe258c7ce8fa71b020a74497496382623a9c09884ff0986134c02a8491225614344b1829d30da204444d892f1f5217842ad85b50d861e2c9588f8c925f0154248912b095e581cb22892f0a56185c10991112fc9258e248985d244235ec6c18663095e581c1fb8527025e06240e0822514f925666c08955a5ee463cc36494b8066360c4a0d1ab25ed24be02a84912256145c28e84d330ba488401c83f701ea0092494c4af088e591248fd83117c9245e2f985e9215513fe27f8746922b065422f4747804e3bea36bc4b70dad13fe09884ff0e8e009c36184b7044e3f5c48b9029122a246eacf85be922f305491080330c3a2f9481c876b0b7d245660a8035237a4884378928110aa4ff40c1838907ee0a2c34b85bf0ec22b0a3a3c4ff0262009c3a386c31c811d1e11386c309863f5c6ce802f288e023c81b44ffa4420ad4c0e84ff0512095c10e91290d36135c5f793110e8e21943b6863510aa4ff2485c6172e7121f625786d78de2215443f93fc8c23427c114906c883700d420d41c98d7e373a098d3350262134c43e81c90dae240c30846d7a442242a0e4c13100aa124489585170a3a134cc2e86e710fa072436b8bb70a8e18463088ed0921f099c30e82931096212610995608daf488406e8849178507260988055092244ac28b851d0dce503443e81c91dc2243c36b8bb70a8e356c48a9007201e3f64804829726fd2456a06829d0c223b6c81f937f20811b5e615902b0a8e1b5a487c055092244ac28b851d09a61b9ca0692210a8e2272424c84911f9242e24880552256145c373851d0a8e134cc2e8605096656c413d88fd287210842b691e6920702ac49148dd91ba4e0247cd5e5069123de35f8e3c91bb0a74bb748d588863f6c14b8fe490fb21f4910813100aa1244373912b0a3a145c2df854789a6617431b8609239a151c285487d8262134ca7c80dd2442015443e489db03a2194958487da536124400a95b1225609ec28e94390511105e3618fd68263009c77d8027082e072443481311d7a009c9c28ece83934a040e44443853a21f2196d1610d35072644e848f00aa5944221889d095e581c24780552256591431084d330ba18dc29597e504fa0ccc196832f06be0d9429384470896072410581870ed24a4c3a483d4913b009c44e8efa916f1b0c81b489d804e110c442c6c31d9d21f61498eca90d31b0c6ce4443a442037401c932b0885218e0b08b1e90b712fc2618e6890ab00e4249850130d5110e25782b524ce4ba434082f304ae087422187d90d35212615e842105e51ea63bf9700814f55bc053476b89ae10ec255471392820d22234c27b074a4ddc23446fba4e203c401246f38eea1daa365c4b307d715a449b40a7896e272c0b580a4804f))) (q (ReplayFast.packedGroup 6 0x136c12190771fde136c121865b09b6090c03c902b04ce0a4c0178165013a206442c86c120fe234440b9123108a21346159193009e17945fe961905c613d43a68ee109221b9c38e912b0c6e185c28b851d06921cc42148b410fd60d7c346414b8262072c046810323260344027807909b62e046e88db9095e581cb22848f12524da40ff872d0a565304280852727fa18dc3b88d6d1ba624b43a4874504fa12941b2815b0bca06041eb87ed081e2a9a098c0d1011a4e3475641038e8e034604680d10d8601e475b40d1811a50c4081808d02620344027849122561474a0681cb00f216fc468819c81a3040ca0680d1029600bc9c181588187171c061415981a2052c0468103232604c4910804f00f2136c24895a3225618dc28e938d1d165374448881b2b321afc7658edb0eea23441a481c308521cc40c98a7881a3040ca0686c301a2023403c938d10f23e4a068c14b020604c404686c30aee00bc03c938b01a23a2c12d88ef060a1bd42af8817095e581c891923a8297040ca0681590296023403c817e833b070cb37417fa9ba222c45586c32cd50566081940d011a04c408181591aba4a046ab41598d8615dc027807909b6366c257960726d207fc2748575125a1d142df94c1305d052e0468079271a23fa081c159020600cc9c1808d00f2052c2848159020604c40138f3b02f3308ca934159811a009c03c88688207009c081808c82974e340464131811a314c0a58131011a1b2c01992f71122222c40d88ab0d8601e4b4b946f00f259aa0a5c08d18a604c4046804f00f2136c0a582430d961b0c817902d1b3612fc2f4855b02ca00bc04b83251021052e01381038d86488403c8103205104c604686cb033a136c113824318a6067403c88ef00664bdc44588ab2ba218047c9408d826213fc046838708ee052c0bf93ed006a2a3cbc489051dc215640e0843f1e6638d48048fd902b20634266844902f110fe27f808d070e11dc0bf93ed08be10fc721445f826213fc046838708ee052c0bf89050a22070401a8a8f1dc24fb40c6845f05223b42288c905038200d45478ee127da384c79e8f63052224520bfc14b09fe0e1c046817f08ee356c0ab8e9682ff0e1c482808d1bfa0e1cb23813109fe0e1c0a5847703821444072817f13aa198e0c681951d35144627f83870837134c1fbd7a711390e1e1c3808d1e0d0e1e27f940d083613fc1c384b725260fdc22884d300aa1abc248912b09da15d449694e88837052c046838708363b8425b892509fe4fb404a84d309223c2428881950bca582442095931da10e1e1fb808d02620e1c8038dd12b6611a630e93b0870f13fca0683f70296023427f84d308d2364471a900900620e1ca3744698296023423481651ab511a61fb861d276202346ad43f7811a13fc09883f72f161b5c77743f78296023427f86eb08d236e472c8fef20ee134c1fb446989fe015423497750cc511a627f84af2c0e0154247912b02620614295808d1dc213fc269848f30ba015489584af2c8a1884b03803902624b8cbf280e508d20bac910868107261d0c22546eb811a13fc26982430dd63fba38ec84904551bae04684ff09a6090c83b814b1b7239641fbc02f28de0e1ca069078870f2044248960884870154257977504864da20a5c1311d5a023609884ff029602341c386eb27da1b0ca068e2d07ee391a375d3ed116511264218841106a43d4a664387889213fc1c384770296241401a8a8f011a12dc949855927da1b0c2618ecb0dd63d047ee818d02b253744438717a1ea43c4a6646ebac0622a4453888929ba3cb40ac833a889304c40a593ed0bb1102625b8408870f0e1c04684ff02964fb4224940d0d861bacc0095fd2d4e3cb2224c08d070e052c9f684b7124a1b0c22486eba08a0fdc7ed4449abfa22a444494dd1d6d0e1e04684ff029612dc9498131070e503422893ed03821abc3618f7b1f2a1874112849115950e1e046814b096e4fb409889250d863e4c7bd96a91f29023627f814b27da04c40468387250226fa1c3d3ed24421b5c4df408d82960e1c36193ed01190e1e09884ff0296488436b84b7070e106ca068409a5261abcac34387826213fc0a5838724421b5c9f686eb13fe503422484091e9a600484044099162211c45381950bd20cec0f08f4708123ce2375c14b27da04c427f92210dae0e1c25b89250892229c44d92930ab20154248912b0a1a2e942dbc4c3032a17a42db4449abfa112236bc4b72526134c12186d70f710e1e1c393ed12351b5e269848f30ba1b5a1c3c7b9096e4a4c9f6922109a623bc121d645091e61749ff414b89fe04c40a58243070e1bacb2384770e2e1c7470489011c191c760ab93b12f4e187447b47178062386474592f71122206cacc96471c391bae1c3824309fe052c2698131126234e430e80330e3a34da1c3c4ff09a6052c498814b2c8e1bac12181311be20e1c7188e5d1c9a00bc25f85e9053a469a375c2430dd6052a121c14b120a1fd412184ff029611dc43e964709861c5c451818d02ae52c4bd3897d1689228e2618f2f1e6e058c0ca94b12c0521f63fa824309fe052c23b81311d16591c38b8f851efa0574a9c94a48feb052c482813109fe052c23b824310fa591c4518d951ace3634b0181590fe9228e019861d17ca1afcbd38de690fb1afc45142438296241427f814b0486) (q (ReplayFast.packedGroup 6 0xab42f084bf005e469c26f86c3088622a440982c92af65e9465a42ad8ab6178425f805b005e478411088cd102651bc64d417f83fe178425f811b020600bc04686850d8609ac068817f09be0114023827f115222ac409880d2f4a01a416480a92916426c07481ef03da068c56a8adb17b62f741aa82ac862b145c28e854684fb242c9d841ff8206046c04681ff04fa61040a8427da326016c26982bf23c21a7c84d818b080a0c5466685ef04f90c5602d82bf2136134c34f91e1005e2fa42e781b926d2096c40a888b29ba1afc686427d805e4884666946f02ca204440a881721e2222c42292f703c2341c257936906b61564ae692fd1dca1d341ca867b2546111c65e41ff8236040c046827d0bde17b40ff82c904d6522c84d96af01d2062c0d183150647057c2af883283ff016c2699221057e4a0c8f0869f213618ec32281ff06462fa42e793691f5d0c8e8c984d31f963ea4246879326d2548404f97c084fb040c08d808d04fa09fc164826b2916426cb5780e903de07940d18a8302be0c563618f4084fb09ac01784d3057e1a7c84d840504fa12bc9b485590b9e2bbcae68ee502d20a7497e93530e9a001c9f4867a84fb0afc84d805b23c2062c941863b04d600bc0ff8ef317d206e412d8811102a43c440691db0d7e0014a658f5283ff09ac01794dd0c3a4d2c44788912762001c022884d0ffa203c0b28169045a199c13e80688207046c046810318e60c546a183231bb6010c261802b170a134c910826b223a254c4058809032e222487a8d6f29ba02c435f8dbb054e37849b484af088e53a42b9857103fd0c8e0218b8524424474405888929ba090c6dd431582060c5408d83230b56016c2699221057e478484d869f1b02101425d8dbb095e0f5e192835a862b040c6ed808d023661046ed8be90d7e1b6204fc4af088e15cc04f422180b60afc8ef84732135040e110810302360234135831504fe0f5c2f0843f07da11262468ae10c1216fa21fc22107ae00ac4a0811b02060c5436a440f81d2182c50443d78206046c04683d704410fb607483df891a281a1ebc3153082197218ac26b0056016c26982bf250647840bf909b0d3e18ec0c5831507ae537430e86bf111e2234448942b04c621343fe8845101e001c116866700d20d4437c954511e221741f685ef07bd0fb66c187971b110f7e1878167074607821ebcdbd0f2e132a18ad3690b9e357a110c11b020602341108c75062a6102110c11b02060234344855b0bc212fc02d82bf23be426c23988cf1159040e11083d72a1a09ac01584c3008653d406886c30b7e20240818da287af0234110868885c712bcb128289002a118a110c22105c60f5c1f6802b075a0f7c6a243ed84420b8c1eb802b12810f5e69e81591b7a010c88e86bf1012370c87a89fd24390b8e08d82e307ad0f7e35f97271a950f5e26994f924421afc1c382431bcd0e1e25784d324420c96ae68268860b072413442e382360884269961d11562034257802b244209aca7a82692b9a1b4213ec35130ed09a625794f92562607433f844721cd090eaa7848d002213ea114c4c321ea226cc2395148443023463541ff8eda1bbc322869c839312bc26994f910fe19fc9fe86210c4e14042a683ec833b1afc852411b82361bf40138884831f1b0c675417f8ab6178425f82bf01a20104b0e91df21ca19c4453411b8d86046a0a5c54b1b5d046e04680270236052c6888e672aca063a0a5c08d004e046c0a5817f004e067413581c91c825b5c79d41c9804e37ec13593d50d7e057c7af97271eb106760138ca483271afc68a417f804e05fc0138193004e00bcb0e88a91156204c40697a5193238440cdc26b29e9052e0a5819d004e066c013861d2762059435f82270392559473488cb1cdd072668988cb1a290676013817f82fe066e68895651ccd05fe01789408297009c0a5817f205208a481c417f804e18440cd84af1cae34040bf804314c1066e4928d131cd209ac9ea86bf02d223ac855414b804e052c6758e4102b240da0a5c0270296064a0ccc04303b9064e6888e67031f41b4257804304d64d4c35f829d214a573482c417f853a5954828414b804e052c72b8d0102b3010c068414b895e178425f802f234e587414e88a91186052cb2a845c829712bc340874d07be13d44db411b9a7e371c08d8c6e8263065c2f0945a81db1114015804301221784b0e945b115222ac0cc819b11122034ab3845729ea13dc1348261044203b208dc04309864474068880903923724081d0f5259e4872068c54b22390236046943101a23afc0ac8193270a0564081808d25022414365813101a201e47a4907920563fbc0ab818f005e0a4c133809d1032204442690f10d824f2c83f800b25825672081c159026202340688103029605fc0e580751d7e046c36082c908ea3c3a08dd4a5102243c474b94d90235052e0ac81310326040c068808d1d7e3c1c03c814b18a63c220a5d5bd102e211440c885905261794133890f029505660688d5a82970b8c770410381a23afc0a58193052600bc09881590396040c0688075013a205c891819d281a1b040ff419d833a3c1a0ffc08d0206464c068804f09b6313483c90bd095e59149b481ff2fea188422594c10a4e24b43a287e8833b2ff427a97f51ddd064e068808d02ff01e47684159829604c408180d1011a) (ReplayFast.packedGroup 6 0x5e6cafd82a703161a7c34e86470c821e6421b82ef04be4f54a8f81550c2e0c142bd867c815f00740078c09004e3ff491080af04863fc2057c01d001e027c71b80431b2600a4a64979b054e4874320409f803a003c6c980271ffa027c4c2805b23c23e0cb0188a910265b4c8cd409f803a003c0138ffd011a4044c20800f003a40445f48640801f00746a8801d004e003c75e40458d7e4012007c01d16f2003c2698029003a48840468045013e16acb0e88a9114e22ac40990f5101a466cbd88169015e5e6ca7a82a704be0bc434f82ef01c210dc215916326d23f8a057d4f91c6211cc704409f803a003c04f972709a653e491082430d7e3fe204fc01d001e3fcc1c386bf2035011626982bf21361a7c0c5878b008a17842ad8046808b1afc7618be900d212bc7fc400f8052007400780452c3a22a440988892336115c0b4861712220bea022c04509a648842df879729f210ec55540458d863f72007c029003a003c76184bf0bc2156cb0e88a9114e22ac444889b101a115c11092b31be5003e00e84d329f2003c0149221011a011404f84c300865cd4a64979b015e0a9c0c5921d0d3e1a743cf8647153e038407e919b2f6205540b485190bfe04a4a5a820b08563cba07ec49d0d7e303a04fd72711ed011602d8be9057e478484d81b904b60e2c40b8813224622a435f8f8b0bde09f200ec08d0236040c07e801d008a348404f8d05133e12bc2698119053a0d5467d41199a4212bc25f802f09a6488419291a6813f00bc269861d25ee2244445881b115656f435f8cef1a4e027c6479603168a4ec4c368ccb0bbe055467d842b0eea44a4b8993030fe6191c1b18280813f016c8f08be519950116022899e80d3134c0bf4045ae4e29ca00ec0fd020600bc08d84d3004e1a1404f85ab097e09ac361801d008a02a402194f527aa254c9a98809101a05540c590f511565e6c5a282a70bbe1a743238069205a16fc10488d480d3023454f80e1055a0c12022c685004e040c04f801d0d8609ac07e811b011a0114722827f205a488424695812a42281c28e851701d2151c5918448808b1a140138103013e007407e811b008a396c269922104c101162d584d300b60afc8f0909b0d3e062c202878b008a12bc9b4835b0ab2573402385e91f3a123414e8eaf03122a42023c4bf2316137a022c4bf005e297c7d391a72f0e0a747a5965520a5007613584bf005e537430e934b111e2244445942b27622f940038045008e21343fe880f11560a7435f822d00d2137c1a8801d0232199c414882b11b6217432186c9061d027e08180fd005e046c269808d013e130c021826b2aca44749ea895326a61afc404880d02aa062c14e90f511565e6c5a282a70bbe074434e8647058a48742df8fc51dd610ac18242c5a10243241048ee4813f040c07e811b011a027c135827f172a0b1472280e3270a281c2468e5a858b046c0469840813f0b1413584d329f2488404f830b0486396a185c4d3057e2fa484d869f0b9e4da43e5409f89a653e49108e772102016c15f928323c212bc9b4909b0d3e19147df8559031610141ad95cd181620cc7b5848d013d0b16135802f29ba18749a5888f28564ec40038041109a0a74116830b0d7e055426982c5087e5c9c73e443f857e47845f4909b1f8a06e441d42c59cee3b9486492b1058a10b41de83dc82ff0afc49b909b0b9e1a7a07ec08d01fa200407e8103005e046c269808d02fe10fc4a0855b0bc2130ca7c802f244258748d388a9114e0a7440982292f4a025c0c581551932117c239c4af08b9117eb298cf6887f117c26994f9244210fc23985ed048611d6b938d0c88e700bc5a288a910265e9464c8925095e328a21fc45f09a6488468384af087e0c96192974a887f130c0178b45234e22a414e8813087e5e9465e445f8c3a4ec4b9a816902be326435f843f1936232c658443facaa3b920bfc0fd02fe10fa22ec4470cfd10fe0468c7c86ab573444e41c98986511a07ec17f02060234342826b0392038c13f8a7f0986010c9ea947301a24d4c2df80fd088616043ba8a108393040c0bf802f0236134c91094f9039203444a0961d008622a440997a51bf212bc33f84471bdd0726135810302fe00bc08d84d3011a1a140e484c327aa254ca7a94730d7e05540b4818b101203f487a85df2f360a9c34e8647153e03845568305841652dc17741c984d6040c0bf811b24420c141aa845d087e117cc368df7091a072222fc4d329f2488440a880d223a010412185ed09a64884741848d2256121c322831488bb0d54135843f095e134ca7c802f2442117cbd2867f088e117222fc4af09a653e4910881722461a0433f874d088e4d7422ec2431c2d10fe72e84d30bfe1464a5a8e0f0646062ca2783ed8d7e398a1aac4d329f248841aa85ef07d90d5626994f924420d541f6ce1f048638921aac02f28de0594a238815092e203497e911d0d7e1d340208355095e1a021aace5d1cc614642fe879725c253a4a4988710fd10c16135810302fe00bca6e861d2696223c9d88007109a05540b28169045a1afc18583051bee4c0c3ba8e06860b161cb938e2a855b10dc44e4261891a0c1207ec4c3005e03f414991a681fb00bc26180432a5e2d1445488a71156204c87a880d2f4a02bc05894f501f60fbc13080fc83ff1f04531417f8206046c04681ff02fe)))) (q (q (ReplayFast.packedGroup 6 0x17f43f4415da25e4eac0b580e682a32424007401d801e12dc0a8817f02ba003c25b929309a653e49108151018e03f400e81550ade00ac046804d0c1e22e434c835b034a1f642bf91bd014a00440739493090e0c7c29a820b031605241c98ee5095212fc4a98e4d128239420d2c4b70d01057600784b702a205740bfc70d0d010576007805b011a031c25b929309a653e4910815104fe15bc026860f2b02524c45c869d0d3214d428e835b0a664f7418f83710fb21a020a8d557001d03f626994f9011f12dc2239556803b134ca7c800f096e4a4c2b9856f018e4884046867f25d6185c386874d22e609fc026860f11721a7434c82a7061a1f6407e808f003a19cc97a8e510522391207ec05b2b020b2ca4985350a3a0d2418f8370818f003c91080af09a653e425b929325d624b433f870d0f061dac063864d2442134c13440c7896e4bac33f870d2442446a057c4b71061023ea7c9221088e0134307869d054e023c2618043013b02c43458820811f396c72e97790b9100760158457111a448c3a685c9075a3802007c01d001e3afa00ec027001e007477d4069809a4a4a019ca1714320e3c50d401d801e007403480331b72003c5c18b81015e367c156855c803b01a4b23802f00d211dc019800f011a3b8414e801d018e0cac13f80e3120a5e242b3856502a203f40ae809d13ae20442ca858f011e1b040bf959d184a48849fe417f9cea0cec85e408f9832023a07ec47717be2f8407e41519e923964815907902ba54e4bd140c7815e01a200ec0690966031c046801d01d2134c481890509660b240d6408fa44203f200ed221003901a60078d5b011a01a413f800f0656023c0bf80e3034a05440db8cec82a3038c0a881b7207d0546071802f036e488460c8e431e7a010c0e98150834b023c25784d3011a01a413f800f065605fc0719369048648841498c190349090e04680e3140106de1498a00834b111c505846d0cf6194c38281a5141905fe046800f00d20cac13f808f095e05fc02d82930886573481f8edb27120b24abd925101d25abc79e81ef03ca41040af85e3150506b6269909b0d3e06b41ad417f811e0234034800f065612bc16485f482a3090c820414d80b6522c9a480e8811f00cc0078eee80d3003c6ad84d30066003c046808f1a0601a42579221053a19fc3408ee10c42189c3ba814c80d301a464684af005e134ca7c9221013205445838d1882a3204468b81512ea232ea0a8d221091a06da034c4af2442134c02d82bf00d2439434f840507ad023e007803304d600bc26994f92442023c14e8ee102a205fc13084af160d098672c90772caa5b5c7a4417f82fe12bc1aa42218086074a0bfce5920ee41e402181d30e7505462699283057e0434323864521361a7c0c5817f00d20544257832320ed05fe202808d077a19f434086310da61e94b2a971d03860ccc140408f8066003c047802f013205fc257802f01322054406826b223a001c986884a836f12bc26994f9088e4da433d846508c200443878487034b1914026417f902a2034135802f29ea3962047c00f02fe134c15f869f213610140c5805b23c209ac191808f20ee12bc034417f89a60afc34f909b080a016c8f08151011f09ac0178099102a205c4069123223a001c4258617011d054615f909b00d206e42578f48811f0f2c77093e705fe41dc7d2808f20f105364ba889c8207016c8f04033801e0234019810309a608846cf814d052221420a6c4c718e1040e00780332c8e241c7704033801e356c019808d001e329a019c033001e5374448881b2b7a3b42019c00f00665594a6e8e711122206c9338213284a0a74a5382ed1dc100ce019845100b6478430e94dd11224ec440d814d04b63ed40ab8f60811f579cb0c400f804e023c081800f0232105a081c08f020609840d24103811e003c057810309a653e43618fd524420ab42df4103801e023c05784770966591c17d86c31e5a057498693b0813f06540b183ae811f0234013808f013e063c0bf809f811e023404f800f2f4e06da04fc00f011e023404f826104fa040c48281508207591c017847709a6488422180991022040ca7c944d0b7d09f6162890504f90b16b2384bf088646a42ef844f0b7d09f69c28cf084c302bc0074221920a0fda081cc89196e54c467b409f801e023c910808d003a2002047c08f013e009c434817f011f040c25f800f08ee027c015808d011e0984110827f01c60c64503848d04f908860818221001d0ab6ace86270c420a1691e978884fb34f4c028d6884c3003c8c99221096624dc2b3856501fa003c04f808f2442007436a408f8206027c015800f011e088436183ad1a7508862d5841a811f003c910801d011d040e04f800f096648840818221252624142b38565170e368c6de93fd2b3a1b046f3422189a64884b2382690ca1040e081809f001e134c135861d2a3e24c46a24103813e003c910801d120a197204fc103001e046404f41d18efe2fca0cdc6c3207105fe08c800e823700ac0cd8e68823348841424103801e02bc04fc10304d6027c27285be8207591c22140fda7fa11e2057c9050835027e9a79352803b134ca7c84b32506191492d8680801f023400e8c9d003a003c6c9809f015e26140138ffd011a03f47f88387004e3ff4269889c81fb404471b80430052134cbf594c91f06) (q (ReplayFast.packedGroup 6 0x482046c843108e22248df8453210101ae6c193b11f51019e34f83f905dd01165ab93bf225500aeaf6800e803b0ca448e400f804e003c00e8efa801f003c0159221008900ae046801d194e007475f800f00560074046809d00ce1b7401e80bd1bf9019e007802b00b6019c8e481b680cf019c02d800f0056567c00e808d013a0cac13f84b7252625741649251002a087414591bd0812622459b83c10b9e170c31a870714663c3a033c00f241200ae00e8ebf001e02bc01e815100560074770808d013a0cac13f84b700d6029c8de92e903f20c7c2468066815f003c04e922102a200ac04684b725261ebc13e80150b0646f40f281fb0812253c149406795a22b641d18ad6805702740a8802b001e02340ae402b803a054400784b7252615bc033809d1dc202bc0b5808d065646f400a8289054e00ac07e80c71cb103f602184cd29ea207405840c79c861874148942a815f023400784b701ce160cbeb80a4813b007475f800f2442258400e809d02b2063c05780bd8f6e3bba04ec00f244212dc2698681125a19fc949817f013a09a4326409d801e48840bf801d12c212dc33f86810e1a134ca7c9293009a4ffc322869d015e010c1538067099a0272057c01d1bf9019e0158e73075a41e200ec0af004e3af400e9647015e003c00e808d004e046413f80bd19f233ac148826700ce201205ec027003a02bc08c89050056019c05e826b0d86216c81c8f3b300a390205ec027015e003c00e890500ce00ac08c856902e609ac36190391c82550c05e8226815f003c91080450039019e007817d0039011625b929309a6241434094f92f4e496c32297d4803b003c013801d00ce02bcacf8044815f02bc00e800f00ce567c2df84b72526156491087390d02056408d874d002246f40aa80c71d8102be00780672b3e25842df4067804e0074033808d19b6003c4848e330086105c7fe9221096e05fc3408fff0e9a156c2f0961d2fd622a411388c328ea4e8a033c00f00ce48840bf4067811a019c00e81511906338400780ff19be178425b92930ab2134c057868102aa1d342e488c1067608a4659819502d63312033c00f096e134c00e9221011a03f417f93ab02aa052c6049011088e3cd44848e3700860cec45a88090006019c134980a829703f4007801d011a05440c9815d0d86052a0c9c00f2756134c17f84b724424ae4a7c84470305052e7658fdd1c5a218c79640fd801e00745bc84b7252615644b080af0cfe1a040aa86170d5e1d340b580c71fe240444ca8f82818f3a8cbff8df2803b003c00e959f0b7e03f40079221003a031c25b84d7011a009c39c867f0d02052c2cd82270ef6259424a85c10c1e1a7477e85ef148a0b9c59c411b896e135c25586810ef62594322982d292503f6046800f003a031c910818f023603f491084b709ae12ac2ac959f0e722584340874d0ef62594322869d0d320a9c2e6848b002201048de815514e6064c2c488c1118a43d44458abf29ba32220c9c5ef182d046e91080c70236063e007814b896e135c33f94f909c5046e00780c7003a567c2df84b709ae12ac2b5894f2b3e48844b0867f0d0253e430b877b0dde191434e8699054e1734a49804104d64474131880921ea2afc1f640c7801e0074acf808d004e031c0d68192818f003c00e959f004e06b40ce81ad001e00740468027018e00f408d81cd0db9046e01e8a77044e4eac0aa84b712c21a043a6885b28a622a445588c3101a172408d40c7835a00ac007801d2b3e12dc0468027092a08b413f80c704ca090c3c7819b031e052c72b42438c163044570422d896e1ce44b0867f044e185c77f89951cae0654a2b41b7891a464c16482e2835b003c00e959f02b216fa0c7c02b0b46243433f8617020e1b14741415989a6567c44e401d82a20074910800f011a009c0ac8d1102fe009c046800f031e344c64584b70d021d3433f85e10ab62d9491096a91a024ae49d5822702aa06542c486bf1182345444d833b04521d842db8cb9094e4ff428680f30eb50566007922102b205fe25b84d70956253ca7c81ac82b3054400e800f011a009c0bf81b7116e09fc25b822d007a090c89793ab00d607ec0cd85e1055a056472042ad84ca0a44569424384fe0574116c02b092a031c132829115a106de013801d02a2216c00781b7213e399c015826b12a6550c0cb82272f323d5a0dbc01d036e08ae4de9266836f003c25b867f0d02009c00e815102fe185c42d802b303a0ad493388310e866224109825702d645cc34d82270fb21f5c2f782ef036e097c116822b074637ec77f8195159106de42688af09bd05fe82c8e4f02b23b92076c13101d9031e81b9029128240e200ec151001e12dc00e894f124a031c269808d0a3226ccbda801b002a039c24591bd0bfe090c0f285d681fb48840bf85be803b003c07e801d096e4a4c910980909a61234c2e9357260a24b434040fda442003c07e801d811a031c00e899f0d8633a4b548cf0803b031c00784b725264884046801d02a206dc4a789b32f6a09f400a91bd03f60794149c8bf035909f60738183014909860d8879f0bad06b63b581ac836f003c0db801d096e4a4c3d784d300364bac496857509da123489542438d2a439c145406b81ce01aa0dbc01d0812003a0d6c67f22e64baa0bfc00f096e134c3cb86990c8a25d43b68a510e0e) (ReplayFast.packedGroup 6 0x2822183d3bf28220d2216ac2dd05aa280a0ffc0e914c6199420741e783fe2992090ca250cca2802041c2ef02420bda026c00f009a12dc94993a503ce05ac041924885b7010c9ca8afa83cf003c0f38629009a4e9425b821909a64884a7c80690305079eaab804c81030074787404d809a02040f3800f006e4a6a0f3c081009a04bc0c4849113c502060f3800f009a00dc040802b09a62bf41cc8491060e0b6a18ac4d300aa099401b8307004a16cc949424580aa12442ab912b09ce4b520f3c04d0102079c00780550c520c6c199823512660914269805504ca003cb5d80be848b03d437287f681e703cc05f87930489079e026800f006e079c03d9204862300dc90241e783ce134c026805504ca003c01b80810c5218ac10c84912256022428e851725aa488418a966d2b12571cba7879d03f61a7c1fd83931dd602bc33c892c85b7134c02a8265006e02248958233022259b20f3c00f005647e407241df8c5208644ba413d89a60154132830700d1033ea47839e81071d240ef404d801e0204314862b0c2e00ac10c84d329f2020c0678afd10ea48840c48187038a07340f381fd009a004cb6f894322920e2490282c32b12004416d91cd232e04f428f85d4827b04f40c481e703fa055412c851713f202f441e80a71e110b6e291811284530734902413d83f203a2067c081019e04ec041818703120b6c09e81a72b8904f60078081019e0b6c314831b06620ccc09d8f2709a653e49108083030e06240aa862b0c2e0c4409e921110ca08b405ec0bd1e1d033e067808105b6134c007821929f248843148083030e01344a18189013a04f40a08327045245241c482c32b1204a428b820f09e614e451683b11499033e0078219010218a426994f9005648840418187009a250c12180cf0fde1e4c19580bf06310cae52e850a8633003c26994f90fde1e4c9b29588860b287416e8a0685f7029c15680bc8107134ca7c800f010248840cd800f010218a404181c500560b6c1ce82e185c20f8c51783b5142d0b864ee89d9076227ba009c0132cc5081e4ec82dd13ad020e007922109a653e4040819b0102020c09d800f046e18a418d8f2700560b6c18882e1063204bc1088207269a2a6454a822c85c33b2c12182e10fe61824097408380560b6c007922109a653e4040819b01060e720e6c71b06ca063a0cdc679304d020e1d4832713c20e8c4ee40818102015400783050336020ca99867c810700dc13c83610105066e17d80818336134c015800f24421c6c0c7835f0cfa02041929133060a0cac0c48187039a23a48a4949506720cec116c22d0f9e1ef4538433b8056066c38d867d09a6003c910818f060a0cac0c48081030e07341af924907124b940e5836b064a44cc10f8edb067628e44fb89d1153a28aa19dc2df1446197c512433989a615ec34a85c48657066c269802b001e488438d818f06be02048998305043e05f42df8329a48e3b82193ca1b2dce289a192d1b52bca14cc31b431f9dd62a6418cc9e113de0eac4ec4311a492003a121cee1064e3b2a0d6ca1b0f8a289a0ceca991dd5066e33e8081001e2a6c11f40818336067418281ad0102049c097818913c506b600795a50337067401584d3033644ec1b5871b0672063a0cdc00f03360c7c33e419b801e06740cd867d22fa08fa0cdc00f033a066c3b691b3047d066e0158305033a066c26994f9244218243f996e9062214dcaf2419b825e06244f4883f03350676182800f0cfa067401b8055035a020a0cec67d09a60c14015800f033a0c641958329030e18241924033848600ca195c7d9086a61cc1414329833a0c1430482108633067433e800f0632182418f8187060a003c192c1cd041d0c660ce867d060a003c18c8211063f45e411f43198c120676182802b09a604bc0c4922113d2067438d818f06da197c4f640458c6e0112188c7ef0fe61e64919430f80265a0a182c3050cfa003c16d8037035b09e4a9981ac8617042c012430585b60bfead2800e85f7003c01b81ac85db1f343e98b2c85c7134c0c9966085b7003c01582cba3f2038a156c2ad169a1f3c59442c5855a2c543e68b18855b1f243e387c1164d0a4e3e987bb16610a46508841f141d09f6245852d090d09a652587ad149d09963948c0684c7182c074840f14760b6c510424592ae4cbc3f5424384860e5c9ce424394520e8c518422d947a1ed45204229832653e41c296de83ab11b4332866114d1073609e924882ff134c34a817f09ce122a0dbd78f11e60e541d38a28835b085c122419d93d2066e33089d6831f26240c7828283271014200869e831f43a40ea417f8e1e455a0bec9dd13d22784380834d06222174478865313d6191c8da89ed0f9e60620acc1e503ce0bda0a8c1512762114c6e88dd3118e35fa0a8cdb920ee39647d288c920f1052e6e8861f1ba5048615f80e082372c7c7484119ae9604642f08f711bc2158441941199eea379c19190c881ff2a143328ab481fb134c34c847d0bb9027604e8121105a2c441cb8b1c817b02f49d88ef8818f2a1cb7e80bd9bce370c6f0810718f502bebe38a530f7e1f0459740a7814e179c2f0908727623782053c0a71bb64ec484040a78bda3c72046c629046e071417b4067857a019a035c06b097e54ac26f88a911622224423845303c23e9a035c06b011a078204ec407161e))) (q (ReplayFast.packedGroup 6 0x566929814b8f8e0bb208ccedb02960b14152884f10be22f41a9850f14b501ae8f684a309a6174c28f985e80d30f0c924404789a618dc010d85d060d00760238021001e013400e95cd09a6488403586830ed20f3412c8069047d01ae007804d008e488401084d302b201cc1e6822880d30d9403540478042003c026801d2b9a086426988bb10fe19fc340842b244253e412c86170c520f3c1a7860b00d21a7c9d282e900ea02f44f687cd13cd008600e867f0342003c026801d2b9a1614305957d03b2185c0a8800f0c52013401581a1003a5734305957d244216140ec821909a605643b4807329f24a4c37785592faa13c427684e923f2185c30585df01c6011c2a2847f045a2484499878b10ca1a541e980ef02aa0082023d12b146e006c3e78119008e292c8b383d2808f0f1c432823d22ee08b2010c02120563fa4023902e8343007433f802b001e01340d0803b23f21b720d0c00f009a00740ec81a12b9a18ac0f6c61702a1076600795630099068600e867f0056003c026801d2b9a134c0ac92932faa47e40d041ad8bd6178c7da41a1801e01cc36e81a122ce571c90241a181c608b49a386950e3603bc033831882b30074340411987a207dc11e91770aa501c62f98c110bce3efa00ec00f009a134c00e87690cf21dd403883cd04b208fcc39869f06ca0b941414071801e013400e87750b4a01c207bc7cf164901c6269801d29f2013433c87690ef6128c007821930e603dc91086ef00e2145c07f89890e362c0ca4a84850a720c3c27940ff89464d7c92084f30a721212038c0f7001e013400e877b0cf21dd405d84b700e203a41168edb010228ec16f8a208177459c399823e80e3013400e877b09a653e43b4800f043212dc07b92210dde1a7c33c84a300e201ac11f935f24820f4428b848509e61504108820b0176038a038c04d003a1dec26994f90ed2003c10c84b701ee488437798730eea19e4257866d17c645dc89d80ff0422055428b855109ea08b403840ff801e03dc25b82ca80e33b6c361807111be41fa07bc01d09a61a7cc3994f9009a1dd433c87690ef612bc25b84a3001e0864013868517ae0af415f922122ba4efc1a486ef01ee148c078848509e614e42a092f901fe038411680811476298c5338a5706ae0f9c36340ff83420464b7482e701fe2cac0904119831605540ac81e504be08b478780bd0232197c531414b835a2892083c50d1f3d01ae38d8989050643a412886a080cf019c2f185ed20810076007804d00d65be400e408385aa0b5a033d0450bce40fa00ec00f009a19f4035823b046a08dc18983030c2e134ca7c84af096e128c033801d020e21948b3808307b2055430582fb017a0cec15641078f261e64ac493bf004a03c427788f88107013400784a3096e12bc33e861700d60c4c11b82350476019c00e830309a653e410c886522ce0f640aa816d010607ec0a5840301de041c76d414b89a64efc13e80bd0d2a03bc083c6bf0656367a041c61709a653e404182e30806038c0778edb055a0bec195814a81df281416e82d681074efc3d280250dca042c17e80f5020a154200ec30309a653e4c39869f127e020c00e87ef0fd615142978307090a0fec00c8a5907b10076305916716563b6c787801d04c5020e04187ef2f5e1faa041c30322ce02bc053815513be0f6478783fb0692565c5598e991986041c7ba4067801e013433e806b047608d411b83130606185c26994f9095e12dc033808305de4efca1c8025022203bcc4186952a52459c0578151817a04864ef8ea080d7003c026867d0c2e134c25784b70056488403581cd0e36063c1ee83d506da05540538865264607c2053c7eb06a901ae00784b700564884026867d0c2e134ca7c84af0946004c0f680e90406101c57e82c1052a029c21487df0f264efcac481ff0a2e5794c4184f306921a5427a854125f2522c0c581d902a201ac09082d50dea17a4b3c41d981d208c422983190242224440782d5193e1bd401681d9276a37d20ffc4d32b71029e14a86170c1621941ed815503fe02f4053833b8d9e4ec40a542c189a6080c57e84b7005607b4074800f009a004c910867d0c5253e42519873067610a41a482c10fce0c1c28e853909e656243a58383078201d43ff42c1a44210a41a493bf01d2004c33e87e92982147427995890e960e0c1e080750582081c769433b81d2182c8cb81e701020c62101c4b703da003c02683dd03e3558c0c041ed801e013400984b70056488433e86290c2e12bc19d841d084e10bc8c085a509a653e49df98730d320d240f681f104064be20f6c349277e0d3423e8129022606840f681e7017a277c18c8f7530fe3dc20f3c32703cd0d3626983068677003c02680130cfa18a4251821907aa0cec1a68a5d0c121fbc3f98419229d0d36257833b009a003c1ee815507aa19f4314861709a653e425b84a310ca61cc34f869908fa02f4057918124420f541fd8129002619f41b8853f06990cee00784d306765b148a492050d2a4a1a19dc637009a003c1ee815507aa12dc33e86290c2e134ca7c84af0946219434f8351067646041aac0af01790d4696a84e7247e44aa19dc3dd0026488433e833b03ee0dc4297834dac3e165a19dc3d507f6488433e81290a9e145cc2f433994761ef4533432ba76240aa193c7cd0f7629c218cca630cca) (q (ReplayFast.packedGroup 6 0x3c0da867d0d022fbca7c801d022e06b43c9958901fe022425b862925d65e9c095804f14ba07fc059916103e107fe0448f270a66004c279412b8116003c0da867d0d022fbca7c801d022e06b43c9958901fe02241888f272645022e00781b50cfa1a045f794f9003a045c0d687932b1203fc0ff8089806e09e411986fb2cd9013e00780ff006e00ac0da8bef29f219f400e8681035a1e4cac48117096e4bac04380e5009e022410187f30a7a14c4095808a84070394007958906de150c29b808b89e6048c05f93dd03860e42043c037010e022c93841ff801e03fc01b81b517de53e433e801d0d0206b43c99589022e481411a831324e200940788349058645220fbc1d903ee4ec4361906a83ef37246e28dc71a7e2c7c6b541d99b3a4ec481440ff805600740da867d0d0206b45f7800f1176125407f87dd039a07da07fc1d9003a00ac0da867d0c2e5e9c00788bb092a1a0425b80ff046e076400e802b036a19f4bd3800f1176125434081ad096e07dc33e8617001e22ec79380ff803a003c01391f901fd076600e802b036a19f400788bb092a1a040d684b717de07643ee81cd085e07d6074859083b3003c45d801d092a00ac34084b70cfa185c01381d901d228dc50e82df206a40a481c8ceb132a3e3a0ecc027003a19f430b800f11761a0425b81f5046e07620fbca8d0d2a45220fac1b5001e0074015867d1176125434081ad0f2612dc0fa800f062619f45f794f92b12452434a859901c602e43f293dc83eb003c013801d0cfa185c45d8681096e07661ee815502da47e40ec41f1825e062454341df892a03842c841d983b237246378d3f1ad60b6c6db41d9a7623bb20dac02b003a009c41786c1036906fe9248037077e48120dac5bf206902062778080835b127c2cd413f841e084409f8186835722ec24a41939a0209b4814418f8a7e4c820bfca4d145a293c51b87370f6606fa0bec269149904f618983d4824b2dfc6148c3b187a013461f410b81c6293452587c1105d03fe0718a4d146e269c03440fd83fa07d42aa40f7a32e571c17b40818222149203ad167232e0272034cee11b5641647729051009b00c4b20401d809a4de400e404d801e18a400e8219009a0d0419b8284809b01340078629003a11dc10c80690e065e2400e40698db64934924404dac8e007600e8491001e0134034801d09a6015401b941304ca0864895867d0ef61da488c406b80aa12448a8406980d2003c00e806b009a57342698075010209dc13c8afd08810206269807515fa03da038c08100e206b4b3d8fb681ef003c00e80372e4603be269805504ca124431b962c80eb0134035801d01ee003c119807501de003a07bc00f009a01ac10c801d0c5200dc09e800f006e5c8c269805504ca124431b912b0112145c08593e52b121da43ce837d0cea0f5203ac769062901a6026806b00ea003c034868080eb003c02684d3003a0154132803700ea1244a428127225607ec044851d0a2e5bfc11b966d302e5622077c23704660f549498749062901de16f8eda80eb0134035800f2b9a007431484d300ea46049968127048901d601b8279293e09e41898427024a0dc2035c00f003a0134035803700aa472c33c84a309a609942488637060e44ac28b95890f3a1d02035c04d001e0ddc00ec0ef0cfe003c02680ef2ab200ac00e806b01ee063c220851900ed01ae007804d00564884077806b003a0864269807501fa53e433e877b0f6103f6269851f2bca0a0c07f407581de003c0268313292a00ac5f18335096e4884035801d0432134c10f867d0ef61da4377851f090a14e4aa985ff00ea0604074817c81df00740bf806b0056007426984a3096e03bc57e80fd0bfe11043ef8aaa81fb134c007804d005648840e6842706d207c2077c4d3001e12dc33c84a30c5201ac00e81ab0a3217fc557802b2442134ca7c801d0326620caf2834901d20a0c8c081a11db603bcb7681d90d2a06d407e419383261e7c2ee41d9abca0a0c0ec41ab89a600740d5879709462aaa0d5c4b70056063c0268679001e0c4c1ee84d329f24884035801d30be03a40c095530a761fe40d0c1a10f921f3c53741a1947a1f0451f418f80d617fc00e406b80d619fc035801d02ff48840ef800e82b315ac24040f786ca2f8a035c4b7005603dc074800f009a01acaac8159244200748f684a30432134c33e877b0ed21bbc28f95e50baa064c0bf818f069206d40ec417f803a128c26991ed001e0134015922100d619f43bd82190ed21bbc28f85d32bca55640ac8be3062644eca4a855102fe45220acd167064a08fa07bc00f009a01acaac802b096e488400e91ed09460864269867d0ef61da405d86ef0a3e57942ea8261035e06ac0718349084e1fe407b87d30f9a28f207bc0f714c501ae007804d005612dc910801d0946134c314806b02b207340d092e1232e07c6074956303b301d40c087fe8343146400e4159896e01ac33c800f009a488400e91ed0946134c28c95e50baa064c5508313046a08ec38941198022006cb27406b801e0134910801d23da128c269806b0f3e1e6cac4851f2bca17540d58349084e0134007801d005612dc910806b0f3e47b43cd95890a3e579426984a30baa06ac1a48313035e038c27086f30cf216ac1c6821f004e19b48a486950916120c00c84f30a7e04640ac86c31e1d) (ReplayFast.packedGroup 6 0x4522053c0fd0cfa18a4311862b17de003c053833d065e192c8c0962f022253fc38d41118c2e044498d95df07aa055411d806b01c6068405e40a78cfa18a4311862b0c2e2fbc00787a701fe044486e8733046e0f740aa94ff014d0446033810b806e01aa033c0e30106019a07fc623293a0b3cb0f83312b12145cc4140679db602bc033918106720cc42978545280103f6215973d0cfa188c5f7800f01e60bbca4e961f2b12145c2458119310503ce119827521ba56bc11c8111310503c62fe968a81af136c1668976819b0c9c3958a668173464cb6040b382b6035a045c4b30d79013e376804e81131f1c149405d80ba4be2040c729089501fe259922c80fb15ac9e9407b85ca2602036c02910e501a6b599624809f1b7c3ac40338bfa61ba015c0370741009e04888a4803b216c84b84cd1cc9003e00788bb004e06d400e9221009e00cc3ec802b0eea003c26d88d129f2166c34c825700d200dc0cf9857087101a600e81b52442013c01987d909b6166c1a7802b092a06aa013c00f003a06d4910804f0eea00ac019834f004e555c085807d05fd009e0da8027003a48840278033069e00ac3b08775001e04ac034806d0c2e48841b2808908721f8c059406d801e4884027803300e645e490240698cf201a403f4033801e488402781b50eea00cc036807b00fb00dc10b91492e9a4c44163801729f259b203dc00f23f2009c00e9221009e06d4015806d00f6044c00780332aae1d843ba877301c6042c99092590b0a4c142a087f12d1a1a4c34a8ecf26d204fc0c4812f13c20b644ed407b8e3626243ea836d236a43a4128869a80db003c8fc800f0066569403680332aae00ac07e406d801e00ccad2801d001e00ccaab802b23f203c40c7808a806700ac013801d2442013c0da87750ee6003c33c8033226e4e94040825300f603fc05c80690fc601b403e892081734e9489b84db019a1a7403e80b9124101f631180f3030501a69d28069226d01ee00e808104a6003c0199137036a00ac910804f0eea1c8c3ea807b0d363b84c21807c810300cc00e81b52442013c33c800f00e618ac3ba87730102136cc10859b092a0c3408b4081801e0074910804f036a1dcc0158033274a1dd404087e30772060a07fcc150d8630ea040d3a5226e19e4034c77901cd00ce00791f9003a03fc129800f046e06d43c080272442013c315861700561d843ba8773024a01a403d807f01121e643f8869b07f600cc1c981fb01c901fe31580e302b101ee3b0958904a608dc119878100e61f843ea869b04a246d404483fb006601ec036807f12420204275854e81ff003c8fc801d036a1e040139221009e003c31586170ec21dd43b981252b1206bc0e280ff03361a5c8a440ff801e18ac00e80272442013c0da87610ee61e0430b802b024a562431187750b361fc4253852d0a7213cc07980fe838b19e403987d50a7e14cc398859b094e13cc00f863c835f0074910804f036a003c3ba8073022e488402781b5001e1dd40398f27240906b624a80e31439045ec1b8331022d06ae0e68b4082b3125404382530b21045e10a937282270cd41a2828282171254071829881fb038c0ea40f1892a022a059cc29182a307c0598b7e81130224ac440b3852e1fea043ca4b0cb22922037caa50f7a2ac2027c01d009e135c04386810cfa003c059806f009e007431481ad232e1c943cf879b2b1202240158311011200dc11a835d127649c422092b71266081427584ef0aa102ce340806f009e135c00e800f01e202cc037804f0cfa135c57e94f9003a12bc24a84b70946003c314859b232e1e6cac4851501fa07d40d792aa81fb135c08682bf250645841a18331025a015c2e5855481670074007806f009e135c05980f1839a0b9413793670cf902ce33e804f09ae53e400e84af092a12cc25b800f00de009c314859b232e1e6c085958903be145421585ff01fa52d4306406f809e135c00e806f010f1e5c2cd867c80df19f400791f90166013c26b801d001e53e42cd81170f365624044800f009e135ca7c801d0b361e6cac481590c4618a407880870166009c03781132bda20bc07281a08227459c29f8013277501be007801d0a2a135c2cd80270bfe049c18885d51e0a459c2e881a109d601bc4994087801e47e400786290c4602cc02784d7003a53e42cd81170f3656240788089010d03c625b8974810f03c402784d7003a045ca7c800f0166044c0728086822703c4007804f09ae53e400e859b022e02cc01b868105de12cc15c869527ca4f04a6d801b2b8207c4793823c81e3003c02784d729f200742cd879b2b12045c05981ab04f209c4b3697f924e243cc29080f1022506ae00e80b3001e013c26b94f90b361e6cac48159022e0c44043916703560cc4c1b41ab806e49c4a6d8933040207a427785d48327089c7d840b3801e47e400e800f035619f4059800f003a009cae38681096e57b408540b38cfa003c05986b10d0212dc00e802702160bbc15c983681671a0425b801d0c2e003c92c80270476064c76f95ed0165064e34084b7001e496400e802707ba0554af681d901c60c12095c33d07f20fd419640ff954607da059c49501c6281c5268a2d03260ecc9d8920b03b1022e0719508809f06d400e800f0cfa1a045f794f9022e03fc045804f035a1e4cac480890c520714188404f8116))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7308ff70986003c014826b12a64f540c5815502be594c7a841b58d6a423c72f8ff504d659549ea815f1e9d06bebc88e5e835b1ad47fa419f833a1aac01181ad28e2059440890f1033e003c8398ba92e3e2ef47a8818b2cb9067e0cf8198835b008c0d6800f034106b642b802301aa06b48ef8103287a01047f680d120dd06b601180d511cd06aeafe8e60834b3d3c0dc9088834341cc94e8fac833f003c06f419d8d5657b477b419b801e1ad46df41998d6a423a0c7d2212af60dfc146801f04360874167822f06820cbc20084252dbe128c3bd97210d0502fe10b9249006e0e2400b80bf2cda473a050d3a5006e16c40c14053896e00d48de95570d021db431a80a117320fec59f82cf0282014c27c417f8982392a0bec0230279056624295a70615053e0118dcc825f539c0a7812f02a3003c4c1414fa9ce1b0c09741458d56369a09fc609089d04f6355903c825f3b4400786ad1e1904aea1a809a824b008c01e93f31d9d0486c04929282374ab433b40c78b26031ca60849f094e24f208cc7270911045e2ad85e10199044e8ec886d294104460118d3e82173ac4a378d6081fb133407e40ff8bc217a47e040fd8052066207bc331059d03cea9096ab2135033e02a84eb09ce23b401240cd82d256342a440c78c0e1ddc92f409f8426027a05ec55b02ca1794a6240bb8072581c233849f24f6474a05bd3050aad02be24690e126ae5e7c30792cc814f595c23c409f8536099c5ff409d891a5482045c4af25d9022642a93fd0de101360268d62810f133c9fb4083a326310203dc09f02c645c203bd6a91bbd01cec36912508dd019e00786bf0d523c32009c013096e4e94bce87788027004c007806700e600dc924914907f660541679205239e0cc438a83c7063501ce033800f00261e840718217249245243a183fb302a0b3c1a18345066201dc8ae822d1db601ec9bc808b00e602fc12a407ba4921d0c03d91732a6608fa03dd2492ac60f24090820680ef0f0c50a407582da5d62033c06726f2004c033933700f61dfc259800f00e649248a482af056252045898075095605bcacb84dd00ee10c404e834880ef05bca4095970562185cac5807704be029cad7407b8026019c3bf84b3001e1e8410b914929024de4255807309ba01d4041843100f64dca041c4b316265204255937922924924007822d05ce01de902837502de11ec302813b126605141054075a2ee1ac2033c8bb0026003c03a806724921d0c8b69173047e5c1412f819d00ee376473a93d51a3d019e03a80130856562c10b92492292558c033970b0792020c11f82e702423e6a041d56303d901de3558f2280eb003c00987a1249245243a18075085601ec8b69173047d01d69248743229201d48b6878322e61c1411f82e7045901d68a482172e16019c11682e7240a01cc11f4067842e5c2c3bd9177017601cc902404d9e2a057c74f4013b0ce004c026913703f24e92026c0870026013450a800f045e4522026c00f00265a6403380870cfa18ac31495a1232e01d433e862b0c2e01dc775804d213a39d46ec907f217200c40b49502809b008c8528dcf20ea01348554077801e19f4ad0862b00ee09dc25e829080ef12540be407585d6037424a8a8c80270694009406fac5e6052009c067010e004c03b800f0cfa18a4924914907f61672009c67d0c56087c007866d2b16125400982f705e60e94aec817e802719f4315958b092a004c00795a1151a0b9c8a440138cfa18a4315861725d6003c8b395c723020cbc037801301ed01be007867d0c524604197833101fd004e3d380132b16125403a808903f607bcc24806e80cf06940418037001e021c0338bef0cfa4a6c06e8a15262a53fa041c08700ce2fbc04182650022006c53d8ba2814f2e7c61b951f16e1020e33e862317de019c043800f010644cc21080f28107003c0438067014e5a640578a1501c608bc0418edb1d9602dc06783bf05c102be033843108424efc33e86230c56185c5f7800f010e029cb4c80af05e2527413e80cd00e902be1749148814f465c314867c80cf003c03387230e4a02bc04ecc590d5631a203ac19d0179019e0078bef0cfa188c033810b21ba53fa033c09d001e618c33e8087013a038c12186290c462fbc00780a7034201d4a018066814f19f4043809d01c618ac30b80fd063d019e8c08067066253c204ec67d0c52188c9758bef010e003c053823304ea1ccc1d280f3067e031c057915326361014179809d1dc23b94b5182ad03f6053c6fb8aa302363b8a063ceeb013a0fec14440a7801e19f431182ef293a5764ac586290c56185c5f78087014e02bc77580fd018e3c3a07ec1550179029e8c08363240a00442458533090d021eb23800f010e029c03d9148816f07e40fe81e6814f021cbce80a701fa06fc03b4087ac625e7405380fd00ee003c33687a7010e02bc78280b71e1d021ebce80fd00ee19f43148377230101de33e800f2b4218a4315849501c606b45268077146e465c04340778f9201da07ec67d001e5684bce86290c56185c215958b092a5cf43d380fd0e6608dc05783dd02da054207eca8d0856562c5d987a723020d8c09e83dd06fe07ec0a8808981122c82053d79d014e0d141a0800f01fa03fe167914881fb1c94391842b015e2f52053d2eb17de248c0078bef0cfa03f4053841d01fe) (q (ReplayFast.packedGroup 6 0x71c03241198e5204620e3c7770c064bbc0e395f883ff023c10486ab0d7e433a040c0810a064fcc2468479002a00fc2a682011dce080c0ff8815101a5d8cbc8865484071aac6f4420183a6180cbb781f12db607ecc36881121ea4d44bcd41ffb0da3b120fdc6ab0d7e3a220f8c6ab18cd0206040808f8d56432a040c48d08b24964257867f0c4207ec047868103e247c440890f52f360a9c144828b00360054319874308c6020424441fb8d5639ea0f8c459053a2bc20edc7752a51074e31086270a0612bc0ed905d27f9071e93d84a7090d042608481c6838b03fc862408f8d564182026c08f009a07140079752838b013404787da828b003c0118144811f0134047802302fa003c0a2c6b52075023e047804d028a05fe00789b4828b0134c07808f809a05140fe808e82bb10bc3b283d8811f057404780c389aa016c2469521018603a401e8158811f2d0c910919309aa023c26a814d168612bc246817f2f3d057635a815d2ce6583c26a8577091a5e7ca9095a70a2e4da4c048575293a1d24147415d82ba59ca0bfd12d0cfd057626a805b26921234bcf952124b244b40f8852904fe2d020a2c04d028a003cb5a4145809a0574bc6814482bb01345ad804d1686051401e922114ee3b2c0ae899710c60714388415d82ba05160a2817f001e07ec4d584c328e6003c324417f828a354c0bf94730fa105160fe814503a6488402f871083a7354c5ad80290086074c4cb4145828a07f600794e683f7003cb324145828a2d0a0bfc4c302fd051625796290e2212bc0fe814503f6063c76541fd807e452431582172e4a09020fdc55b0bc200a40b4947d25f9079e40988352cee51ba0dac4d503ce5c7a026c04d036907e635a800f195906d635581f70d6a32b202fc1b500bd07de0078cae83eb61740f6404d8d5601320f4c1e92e7a070a0f8c4af2ab507b6257844683d30d0c087848b0bf6192a0f3cbbd25be4da20efcbbd029305249b441c5807a4ba425884d126d2249c2b587af0036087413286ee833f06244f74117891a5f4a02fc48d09a2553c28c85ff25866174008805f262a192c23286e309464a2c2e981b10f465bb409491d081e71cc414040b781b6284a026c117009a067c07980b7038a50746b141c59d66583c0e28f1a816f03cc05b41d58d6a42b20e2d2c728e1042e3c592b081e7045c02686b5057e003c0cf81ad00b6584c0858d8501e6583c6f140f38bde12fcb0188a711361234079410b857e067c0d6805b2c26003c085881510ee2034af681d52c1e003c80c81c51ee5075684d800f03723c62085c02902150716135911d29ca0c8a0d6c0230389067e086819e81830accbaf801b0181067e94e80b780463c0a026c117033e06b40d780b70d6a0132068c4a32db101360119221009a37346f486150086366425780231b9a2e2c99280d11bc9013602688bb1e3d013691081d5091a013425781df09a2617499241df9d8e010c0688f1a809b010c2bb901d0d7e034413590d721a24f5430484d10a3252d402641d58052008c02184c3200609ac9a9895327aa0a740c5815502be416cb298f5c816f06b40ea95ed0d6a488400780230086077c0f380b72002034485340b78c12123421b850b09a6617431b82b5256244a417787930faa1914a5b80b683cf010c0f380d10d7e407a0f3c6bf21a5077e0078023098606d435f90af11963d6cbd888112eae48720dac4d7036a1234c2e41d5801e010c0cf81d50d6a378caf680d11b2d07663cc87930faa4c14b6a41d5801e008c0d6819f24421ad46e58b89036906be35a81ae819b0a8c06641b5891a18dc26985ff0a324b0c130864502521154aff41ad833e038435a81ad036a075426194731ac507562619473001e17bc02180231b961234bf58a451bc617f437f41ad835638142f78023035a003c6a39471102622a4007848d0d7e58745228e870bfa39fa0cfd2b9033d048626984b1091a43849ab985d259a0734090419f833e1ad40da9801035d0736246935721c212c4961894f2f7d067e91086b5033e3a7c0078e9c833f008c0cf8f03038b003c780419f833e06d6759800f1d61067e0d7819f008612c4afe97eb1156203488e848d1e3e49642d0419f801e010cafe97eb1156203488e8ec5033e3c620d7ce05001e380a0d6ce6d001e39aa0d5ce27001e38a20d0d81d1062050c255419f89621234268851921c24d5cc2e862d0a0209720cec4b711ad030e26a805b0a3a146406141178d56045c0da8d0a8337156cbdd4117822e067410f819b01b6067c35a908f0e7212dc3b393a2833f067408b819b01b6087c4a6419b833a045ca0e86b503363eb473080430d7606aa0cecef72bda3aea0cdc00f1de9045e3558116833313f4b444117822e066c6e04117833a067c08b8cf719b218fc0b4927d102e448c0078d090eaa172468386b908e9045e355819f033a045c0cc81a1001e398482b8043034b61b434588148343066435a8ee7035e4974c3641999fee003c0d64117833e06740d081c5022e003c77b4117822e066415f9471102622a401186b520e2426c135818b2c060c8c0d241c59f5a003c42b41a18046072c06a81a12b56003c0644117804600a47fb8fed1fc6003c15f810302d23fd484d8f7f2ece1d542f7811725fa3fcc2af81b91e61067e0cf81bf8c7e06d6007864e833f1aac0cf819d036a) (ReplayFast.packedGroup 6 0x404011800f01861aac5a98e6c8187010c9ca979b054e1edc08085f9001e4524b6d40838d6a00cc04182010221020e35a80330022008c35580c30086130c9ca808323050196032800f0f6e3662061cdcd001e06d2019c033283a030a071c66d12e5030e061800f1692030c00780110d6a1edcaf68ec48187030c5af40d182d6518a061c7870066004406180d10d563acc02197eb1e35034600880330f0e030c01186ab1d666004a2b8f031d3e062cb6481a88187030c35a80e30d562f3407693a302d60342076cc6321a203b480e40e3abea078c78c81311d39034678d81311d3d030e35a86ab018657d431240c381b6010c2618023215a1edc9ca85ff203a460c0689134814f09bcaed403380224884053800f0186236408080e3021a00cc0819471102a21dc44594dd2bda4062081c00f11b23ac2019c0a70022030c46c81ad2442004405380c301c6003c080810d09b60afc46c802d08a2464c84d9689031606e4323837904b64f6c9d88811102e204c1a590f1108a448c45481030bde51cc0f08bad092e101c1f087c902723de4a68811d0065040eaf6980681c7008c007810111b24284081813d01c612fc862413d91b2003c080802321420afc84d96cb09b606ecb44864727b6146435f90cd0bfa4b8489c811d8e622512074c0232e4e1ae46e740c38416029e05380112442030c07486ab023a1aac011802d172e4a7485489412382400a092d61d02431afc86a411d9d66093ca3940e981d21aac7e1811d0c3a470480a411d8e3e4ec2074c0230d565c52071cfc1038a137c45488132ada5292061c0a7002200b422c86ab018637944a091c11b31030e0118dcd09aa0662057c33106661824398977a814f00443558e0500864e54bcd82a722921892032c7b71b2d0136021880b103e53d4b9b8abe802301340088c9e809b0044026817f0022603c026c011014e049403280e323f20044032800f009a029c0718023015e40da032c0a7002204f403240ab83ea0562053c01101c604740538145095a016c1649389126e494407480ab0ad9029e08e8011014e030c011903d0d4a0482061c11d2c86029e08e80e3002205f48c984d5095a488423c80a7091a0534a45909b2f3e030c0f781e50c1e071c9f191ac81c700440718125023904f601197e30279038e00881fd023a004401180e302e23904b2180231c8238b413f826b07bd05c608e8011004605c401f94e127e604820b8c11d0022038c0b886b500861aac8278fe1034a591c7654171804600446ce8a5504fe0f7a090d33720750476008804d00ca003cbe44065802201344dc4011802201940df40dfa53a07a45a9820880cb00440fc92210022013403286b50d562db4697944d023901963ae800f0d6a348a008c0650022032600786b5018f008c780401180ca003c00880df24425f8c00784b109a60684af6812080cb0044a0e8011009a019406380231dd9031e0e98023018e080c94281712286089c01184c30d5642b499b80c882e300f4547850309625d942b481730b4e05c490d86e327c5032674a89bb1d79031e01186a51e050196008804d00ca1632036c4b509a2262a032c03d27e61e1a008c065001e08a40118219009a0044064800f020601b435a8fab21125e1cb018f4f1152204c063919a80db003c28c86b521061bdc036421980ca00441148023001e01340868231044e1ad48508991214e5e1c10c8f5a8463043400782310d6a08647894231ac1e003c35a8eb11e325e1c74e422d895a24da063c1630d990046114802300ca003c02680110192031c00786b52106397c7d580432e325fac35f8b45211242442ef8802818f008c00780c9001e1ad48418e5f008608b400784d3056a57b4958926705163fd400d8865034a031c773422d801e5c9c036cab921210046114802300ca003c0269221002201b411682270462008c014800f0986010c35a9719168a1afcbf59469215e429ca3095d6845b01b4c1193f280db004407080231dfa123431b82b52bda2a7a008c06d002208b4007802304631ad4735422d8022008c0078231045a3c02118c4c32c1612b4011800f23e2204487a91830d6a3d6c0cb892b214d0046302800f09a6123423c801127e501b60368023001e1ad4850406d801e254402f800f09861ad4862806d005257b4809826b053a254c77381972caa3db2036c00f18ba316c036422d854257b475e42298416019210fc00f00461ad46e54219895a0faa105c00f03e71ad46b04011802200fc31b985d090e2b7c322927b27c6144cc428129296e07cc93a420989aa016cb8f975f17525cf431996b9038507a626a971f177a4b7c491406580ca16320efc5f72a6d020e0c5866e8103473c3c8920480cb0134910808100ca074c01181df0d56020ca26820683bf008c35581d4836b008c6e540658102013491081df0d6a06d494e93f3091a11e428180a7007e5e7c93d909b262a0cc4a3d85570c0601920e8d31b07a906d68c984d5124607440da40a7891a029a0efc6b52c1e023c25784d500b65c7c94e81b503be07a2103c6bf216108163558dcc84032d4c6a3408181020802101c6ab1cd9080601186ab1e0507fe01186a51b99074e011875e8103013491086b5010104268ec94a1056204220e3c50327e6123423c86050a9a074a040c08103fe12b4b23850327e6123423c92690022))) (q (ReplayFast.packedGroup 6 0x60a015c6c30d6a3b5c00880c12f26040404780110d6a00ac06c90fb018d00ae0158011011e072cbc986b5036a015424880808177187448f408f80560044bc986b51c061ad400884c30046023c05d80c9111617a4b1e40bb81821ad4a6e8ec4811f1ad4780402b80220304bc9812f020204bc00880ed005607cc06c9595017500ae008812f01da07cc015808f0922089a076c12f00221ad407781f301da3ac2077c12f0d6a00440f98301298e092407888951e021ad4008979300c6380c35594bf01de2e3a078d681018103be31d940b2c4e0ad424f981d02d64e5a076c0352a35030635a80731de902069e0801104ee00dc039821711ea020404181050181038e89c84130fe1037e0398ef681831ba4ab180f4817b05bc9488788817743ec113408f83c6085c047402b81b200aa057d40d029d023e0088277006e01cc04086e30fed020e13b80372e0a04ec902407380e607f404140738106003c35a80731dce004403c80c1004639ac02a848f22562e740714073810657b40088083001e030403c86b5011e02bc71380231cd60154247912b0a1a03b42f78165173a488401c8e3b24fa0a7440888171136448ca0680cf1cfe12fc2ad8073017a58642da8e8709ea1d343c5842301761faa064d40d1e31030606f80c90022030402a848f0232020c89580e3a44200e407180ce81930044060848f0106134c007805522561434057808f01da15dc35a8ee71f4203247cf8011018201542478119010644ac35a9221001e00e435f84d325625034067879921a503262698011098615dc0078f87281a49f47e3881101fe156c44d810b0b6903060648082815f03b42bb86b500224884041800f00720374057848f00aa134c08c96f725c6492c0f5842101c60c5c77380c1036e0ffc95840af8022020c00786b50046488435f80af215d03b600880ed25021ad40088083001e015424781192256134c91080390d7e43340678799265103b6011801101061ad400792812141033e28e80ec811f004491080790106003c01c808f27de1ad46ee8b891a8e033c02a84d3281a088c5808de30a1a14746c2855b0b6e065446988252a2a1afc1538deb0d3e1e64076c8fd01dd03a6b88926681c70decc0e40dfabda020a060d1470181033e00893ef043e020a047d2810021020e0089281011e020c35580110046310491084af0d7e1a04858876101110316361903c815f182406e8039024e124c572969d2e22492c8ea82b129aa479a047c6ab0106008c0ea408b850e0ddc8c8406992920e04034821b045e0f52041d221002200e406280830022123c25792630c4e1884bfa808b01be023c9108055023200e407280af019e1bbc2df876117dd031604794e6815f123c9ab90e100aa474c242964d2c7d023e008922101c602bc35a808e815f02bc00880df0d6a488406286ab01d2038c7e640e9802201e4071816500aa123c74290d1119213d4b03849f020e1212071c48f095e498c313862101165fd402a81190072033c06186ef2e1e14ac3b882e705161d0c34040c58022123c06286b50d5637a4257922100aa046404481f10ec21a0206fc01100aa2c0409740c5891e036487097ed26ad030e31993992629030602a848f258902bea068010815715ac07840a58a521222041c48d095e016c26a80ab08c901b607b937280231ad40088cad0d5600440fb404daac6063a008c6c3002100b606d802c806711449d1816b005b57d40ce4013886e1824b7782f3055e0ac409480af251e083a008c01102a25ad4008c013283a004c0198011005a0134007893500da008c032889f2f4e245c26f88a91026222422b8617010652940b183211c5d020e011800f040901f64098889294a115c0b1861706423baa036c065044e114406a82b323820f941448bbd0182006c10e80c5094e1814036877f272501b625986830b3e141431a4065801e037a026c0110066004c02680650d6a358478c97872c0622a440994a502c63b9cbbe8e9c80cb01940638065044e470406a80e280cb1ad494e8eb0809b004c8e08023002201340368f00809b00440268013006648848c981cb09b20accb8f81bd037206ec35a80652e92237c9d884f50c2e1aac8f296890c8a191c2fb81df0a321d5c3cd9267003e01f43778af30e5e4774560871880cb1ad4032406d91b203a40ff40658d5637a4b9386fe809b004c91086b5172e1aac7e697270d7e3f3a009c0330022004c026806500da020c25a80ed261a2652041d46b0cda1aac0d5406d96920196026801300660044021806500da5fac04197a700763c74b2d85f32fbe3a6a041c7b71d8501b6a35800f27b10196026806500865fac35a8f1880cb00cc0099273060101360198013009a019400780230d5601b4736404d802200cc009806524e6158c2fb806d044e12d401684a1010605ccb2d83f1014a005427a82892ace0ba4444804c8107008c74a8f050be65f7a032c03300261ad4011806d1e01004e01980112442020c0328101001e004c07080c301da1aac71496031152204ca52974502c61dfc72a40ed801e1aac74040c3801e00b4021942308ae185cace80c32fd64f62061c00f0d560482009c101001e04fc0fd8101001e04fc3db86ab00264082032c0650d6a351c007868680cb00cc032800f2f4e07c2032c0110d565d8435a95ed00c9020e01980110106) (q (ReplayFast.packedGroup 6 0x53c073814c82b7056c08840e783fa4fbc04240a3810a028c24696010299028e04284ad250202a40a6803d049208ac07380a28457021401e8a8f0455092601e965a848b256ca0a41f5913643d40fa42438a36081200ec0a909920072120d7270f0908fe89381da846f11149534085801e05f40d680852c2a1edc11b8130847b156c26685e52c36065440f8823118620d4467956b0b7607949048111220a1cf4acd423b91b20472042c085029d08163cb84d70d3e61cca1c91390e6259c2042c08502f907d626681950bca156cc239436810b02140d681192c2e04c208cc8d9035903660d682a1046d0216a738085029a502c933849f049902160a7817d035a04bc04282230a3a145c28686e7281a1244269805504ca51949108171027a5fc40a880d92e0d038e359811881b318dc30191392b6a142a042c14f010a04ba067c663040902160d682230a3a134c24895a30c6e1b9c02a826508d607d40a6803501b2033ca4280850a6e038cb8342398c32186c0504237abda014a11ac2a302110236150808c8467010c205411b80521d5408d4231928e12aa089c11303dd0236af6808c845f186c88e849b101508a601493b8844f03c49dc8110821359540f2406f9516105454b406da492452410b806f00d9034e08480d2844b07940f78af8843f062c1b997bc8127024c40f945480db49248a48217275a0fec0364187a41207e2057c187257202ba103d221040d013e372804e8433086c9cc40758ae201d2105c4d90ead08260d686a70261081e144939925510816112818e84071a8c0d642018f6e053a0ffc3430c9653ba008c011065107ee00882d28197004406541f980222f420fbc0110f5507d60088ae683e70044ad941f180223ca20f7c01128cd07ae00890be83d3004462841e580223b820f0c0111701077e0088dd683b700446ea41d580223eea0e9c011180507460088c70839300446bf41c7802237620e2c01118a906fe0088bf0837b004468d41bb8022402a0dbc011213106d600890c0835f00447dc41ad80223c2a0d5c0111ba106a600890b4834b004485c419d8022374a0ccc0112179063e0088fb6830f0044681417f802241ea0bec0111ddd05ce0088bb882e30044784416380223c320a8c0111e0d053e0088ca6829b00446ad414580223c3a09fc011177504f60088eac827700445da413180223b42092c0111a39048600890b6823f0044861411d80223e4208cc0111f7904460088e96821700447b2410780223d9a082c0111e65040e0088f6081ff00447b440f7802232ea07ac0111ea903c60088efa81df004468740ed80223fea06fc0111b8903260089094818f004481a40c5802230ea060c011213902ee0088d16815f004467640a180223fba047c011201102360088cdc80fb00447c040738022401a029c0111d7d00c60088d90805f0044806402b80222e0a009cdfd0023004c008802380f204ba009c0130d5606ba009c6c300fa02543558013015200ac0078011005e072c0118055281a12449e08115006201cc029871f294a205c42293c71e3501ce01584b3005e008c0188011281a1aac007937112fe023444040318d5600ac00780de804700bc03e80230d5600ac007807320e65cd485184b326e2081a017c6ab002600ac0078011005e0154248812f2e1a3aca017c07d00461aac0088013006e130c015800f00e641cc81e8227006209dc06e802f28ba4c2c85190b1248217b4bb9408d80fa1aac015800f10265d14a52877f0f2901f636186ab002200ac007807d27da3b6203ec6ab0056003c6b14077a4924524050821700df0f14037823c805f004c015801104ee00dc9859241003608f48f1808c80271b0c015807d00ee00bc3558013001e3f8405d904c80fb00bc355802300225034015800f018901de01786ab0056003c0398708805f004c03b807d2e6a01dc009807d0056003c35580731fee00bc0e4407d8d56004c015800f011e02bc03e90150176431a03ec08f0986004c03b802b015e019c355807d0056003c2ef844f12fd02be03b808f00621aac011802b001e0044a0690032146591c4aa905a80fb00c401584df11525d143b9807c811f1aac015800f00e6421425980c080ef004401593ed0d56003c0398dc11b32023c6f28077002200ac9f686ab001e01cc04780671bda37946e080132b3a185c48f408f802200ac9f686ab001e02ba029c02b001e17bc2f490c68027004c2ec80c700a6004c047802f0056003c35586bf0c3a4bdc7e893b11122055440d986d1f461dd421696472bee096c7e140c7802600ac00780730af9023e015800f2be1004e029808f0026031c3558031002204bc011802b001e1afc30e92f72762222c0aa88ab0b52433c858940d0249031e015800f2511004e0398011004600ac00786ab20e61afca0680132125023e008812f018e00c406491e3011d0326015800f027e5b6a063c02b096601cc00786ab01831afc9b89092811f237409f802a80a7023c054802b001e01cc00880c127da014c2df40c18056003c48c408f8056003c008812f27da03040f88013802204bc3048437011e16a401593ed01ba4884007801305e60ac498f8d4d030e076c3ba81d081830044015812f27da003c3558b8b18ce004409780dd2442047a047c073002204bc015800f2b3a10dcbae98712e35020625b91bd2c52) (ReplayFast.packedGroup 6 0x7ba07ec0fd02fa140c99082f9044a014a07ed4a502ea07ba03fc56901ee582c0b7817d01e601fc07dc067028903ce0d69465041101d60a8814f01fa01d40f2813d029e05a40148097102e448c2378145029e03dc0b48029012e204487a883702624d8c1538685086e182414491490516086c177931b01e61fc203ac14f01fa01d40c5813d02da594a03ac14f01ee01d426781f325b101d607b814f099e57ec41188cf01f6051496c8155244204fc1bf8075222a057207dc55b297503de001816281cb51bc408889b21ea133c07240ef8cd20a8c88740e9892201541bb82172782048c10340bf9112537c3854041a292492410b82a705620dcc05890f9026a010407780c501ea00dc05f802481cf020c9e040e58bca156c0ca819b0d2250da070cbc90325033e0f28755099e15dc04a80a900c6436407089ef0d1e244c3c289f1004e1f5c39f89e70c7215e44f240c78a025a82034c5070ed22524034821b29e20c7202ec05d040d02f691080bc817707ac8bf81b6815b076c35181de815713545de81492e3d026e9a2808d97520792042c1d522fe064a022d19309aa2ef4baf971f07fa070c199810f0c66620a01cc15f0221007600391a08007003c0d6801d0072000c15080528007026c001808500720074910805f0146053c0298c0501e100760428003013600e400e80ab00520234910829b00be0114bd288112bda25ac0634045808a0542046c0850006026c0518039011a204487a80ad2442017a056d149054e43e407840ab8006021404d814f014704bc910984e8137011401c809b019600740518171029e08840a840a380060214093812f01ba124c074401d803a044204dc04500720074001808500de04440b8814f04660542037c3e9025d011604297a9010a4a0401c801d00de0794151808d008a2042046d1f1029d01be042800f00065c040bd877d252a539c09f866a808b0444a988170807307f404280032572053200ec1fd001e06b400e800311965c1a00ec00f035a021401c848d003a124c16880450006582c34297070c12053c021806f2bda08d48f888fb152620644088815022a21ec87a880d2306476c0c580fb07de092c1ac96c303ca56fc155911d10a6074c403406fabda023201cc00f035a021400197070c1210dcb7792212c16003c01c84d30c6e142cb2a92b1243e076201cc0452bda08d404280032e0e182421b96ef00de053c06580f10132204c6028039011d01be91080dd00dd02360648c3300e5011602281fc80df60d494891e6808b000c0428b7d029900e640f95fb112a202c2649109295252fc12f85af156d000e00781ad0d6e04c409e80a3012a021401c800f244202a4037800303ca07c40468577030a03fc04d80e1015607a408581b714d61234aa7919d008a006ca6b40ab812a15dc0c281f101c2079400787550239026ea0680f0811b021400780cf010a0a8c04d881121ea43c404680ab0256063405d92d9015a125c153813906e60394906954e81cb135c4c780c8817702ecbdc80ee815743d426b90230e6a040a046d40d250203248118102800701bc05180850072003c04680030216104407240038072028c037808d010a06040738003031a044c07a4003811a488408881e7103e000c2fe80ab0f2e10b44b887ef0eca081490e851b21b60a9c05680ee8007000c04281130181039e20880f701ce51c20c0c039281a03fc07840038abe05942f8874f2d9e4bf4460800321e25cfa07fc0a3007201bc04684110221039e40890f521f20a9c90e86b301fd0236042800f011a033e08581a925025ee40de8229036d02360738085019e08ac0468181022603220c0d7b901e104ae08197b901e9039e042818d2f52040a067c15502ae040c2569254811b132409592d9011901be0428039001e033c03780e5822606da037c0a301ce00e4b2a81e50eaa01bc0b28577012a02a40c480e1001e0472067c0a3012a02a401c806f01c259540f280e702ca15dc2b7800f0992033c0de92d9031648043c281b50ea6067a067c0a3012a02a401c806f01c259540f280e702ca15dc2b7800f05461d54095818b24021e140cf406f807259540f280a301ce05942bb8095001e4884a06806f036e031415195c31032205c072887b108a03043a8821f073501be0428493007259540f280a301ce059404a800f244201bc0f480e5036a1d4c067406f82ca15dc04a82a30eaa570c0958819102e062c43d91232f7a0dcc1dd81d700dd039e01c81510f860212051c13d0146039c0a68085244200e409f8111039a03c456380b2823b09044f741139386553a073c039029a021425884d7034103961218190819f15dc0c481e50f0a27bc122840d03162aa4bde91f307e6484ca8c89688147028c0a84039807204f204fc00f035e5954ab1837f023a01f404f828e8073039c01c80e5019e05c42668111029e055c96c40e582e2039c01c80e501fa053a072c195099a039c054803902a2053c08992d8807304f40429281092600e407381dd02e2025405481c1030207cc06789d501ca003c0428151119213d4231849f03ea204406c95c283bb08ac0738171001e088c0d685e50ab6033407881dd03c9088e04280390926232427a8463093e5fcc11141dd899a012c0ee9563019508ae042928102a1039e05180e7029a04f40078685035a05c411e815081cf)))) (q (q (ReplayFast.packedGroup 6 0x4f7c47082390ced002601a800301b64ae4aca81e30cda18ba002c03500064ae4222817c800700142d5800301ee04f408880090085001600180f703f204f40b8811102b61794002814f010e002440f81ad096e614a002c003027a056c0888171006a03dc267809127da4fbc0d6817d0cd2111411b843d104a20e4b9f8005002d000e01680212412079409e80f7000606b4334803902e1000e01a8003015204fc01e92e9275644bc2589221223624e426e848d022e4d5c87093fd01860e24145828d05ce0dd400d80a4804300d4013802127da06b2010c02700424824013817d035a00ec1008052807700d400180a90076085c9d29137249245240a0814305ce009449c920709ba3c9c23d8374805b00b407b40278d4603da006c44510ce0102004c0270012133c00680278abe19a42678093004e001441c973e808700840b84039aad6066c460403582621ab407b400d801a4f22016c6a3004306b400084b701ee133c01680390086012cb148021043a0a2415380b11042225c91380f08043000425b8021006a012cb1486812aae1c342b7804d0c6a031c028876103ed014602181e5099e15dc8b98389051a0a2c00f82a702a602c40c58823108a0e6c0a2404b8042000401a857700950136070807c8097060c25b91bd002a60fa01cc00101ee053c9f680378d5a04c201ac0012412000c0548035006e053c09f805302225034078804b01660dcc145803925e605f201cd3ed24424b2c0348088806f008409e4035804204f402180012412488426784b7027e056cae68111028a157c0c693c90be21c5c3c680eb11820dcc146821d2aae1a0443f874d0e1a162c4af86ee805b000400180a9005a44dc9d2803b2292492403683c505ce481a016c0010042000c2bb80a9274a060c89b803b2292492410b802d00da020415782e702824dcc012833300c100b682a803527da01da010c011000300040a6401786e604cca034011806e04c42ff80030022044406d92210bfe005c0f2817708560834108813f0362086409440178abe000c2ff801101b603dc267802108a211140488161002e00b40d68669004e21ac4128839111600e40c591e7224e053a020c29f2da100e609b80052eee02d2016c38d0059005e07b84370d520512008c0db034e05ac00b83090022500c4fd403785a204ba010c17d0042000c0b18001006e078402f80df2632226441284cf008600040588bc9054e452401840378d5a4ae4098402182fa028c001800103a2049435680ae802f036c21b80d0802305aca5c89c8800303dc000814f006e0084410889700224c640784011800200440a8801716a601d201bc001029e01d40088151002e03dc09888371042203492b8b5301e1004600b80f7099e1a1400080a9029e00dc088801102620aa447d8297009a0792008c00100ea00dc088856f029e00a42bb80950042207c4099471012e04f432b8010804300040a780f7099e1a1403a90d9054e08641449149003608740299405004100de000814f005204ec0b980f7099e057cbd292d91026063403f4021979203c200bc021002e02a40988037020205f201bc001029e00a403a85f70ac603dcbdc920301e205545e3402185a2008200bc0170043082407b401782a200040a781ad002e00a40008075012a008404b80112dea00e2010c00100ea005c910946502fa017c07894a301ed005e07b8669099e025409e81f328e248bc408881b022243d486c82a72af6062406740018006058c000807b012a0544065801703e604f4072809702e22044a0690f501e2089ca0a90f903160a9cabd818923e6007c1444017827e04bc06e8127002e09ec010817d09265f44b888051040d0086097801704f609cc09380dd027e000c91080bf01e603c42489711006e081c19f810f00425c3c98a9310806f04bc05f80f101ba049c248971125a2005c13d813f00b9005e09780dd306a56c40be849101fd0006097803704ee01ac03d8151027a059409780012e0a185c037807b099e48840318095027e04440788055002e07940c492970106207ca0a8041039e06b42ef8a8a8107204c47194a501de03f40be4017842e417c01b80172442022a02ac21720be488404193e5055e0a1a000c07b012a02a402a8491281a4f040b881f3027a04540728001278901be0978277006e01ec0a880bd00d701bc0358102817b04fc0978095015204f420880f100aa124407480e680f7080c2598113281a05c4248928102fa04bc03d81112fde04f406e812723c65c44c1f407b8226124409f812f00f6037409395b125a202f203dc2030226503409e8171250205f409780a901a65e9c0f2807b0289044e940810382fa03fe07880bf825e56b49d98895017e014a07ed449035901fe01480431016207c87e407580fe014c0b8814f00ea2bec40f8813032e03f407b933b2442133c96c959902aa055c0f280ff0a0612b40d6877f0f52169c0df8bf281ff010c9a5817c80eb01d408840fd829e01d407e817080ff05c403a814f00fe03f601481111106054203fc17100ea053c02180f7012201fc1db9269091a04440d685db01e101fe0b88075029e03dc2678111027e48840be8afb032e158422297ef104a009c96c813d035a05540fd860503ca4d04190407582e201d403f814f005203dc26780a9027a586c0ca881f102603f410492d901a6) (q (ReplayFast.packedGroup 5 0x4400ec11902f9004628184ad25dd003600385690941001e0008079008200340138007035600440ed4007800e01040be800d003a00540dd81f308d10056000802103e60054000807d161a0232010c00100e6026c234401da3820002006c007004e00340be88d90cda57b4056400d800e009c0068001244203540d184370c120adc01b96ef2ab90036000807902fa236400681aa800f00040138041007a5f8401f8043003a00040218027007e0094020803d2fc20afc0119221013a18dc84d850d0a3a02e489c818b0e62001c0d581c900420674018861b0002156c26d9655256207943c5849b119a16e2003c151000208d400b82bf000e023c135861b1096084c1444007800208d400b80290132205c8918815101a204444d881911ca0afc26d855b009601f4135861b1096027c958800703ca1e2c08d84990b79012e2ad81650bca58642dc874d2cd1010e02095ed007900fe020803d001e06b2012c001008200f4bf0800f004e005c2468025003a06ec135803e803b010c11a801c8087010c00b401d8002005c00e91f11022224c135808f01da012602484c50b5a11c2021c1ab0392037c0108031009208bc084401d802e08d48f88815101a091c076861b003900fe0ed81a9035e06dc4309470804b0004020803d00860afc26d80232442009401f843304ea0bba01fc0010366015a012c001007e0afc26d922106620164053821500ae009422d81472175010e46880008083000491080d5034610dc30482b72dde083c09482bb05e500f601980010077008c25792210076135422e403b8002021400a8001024245fc0644039aa9a00e2011c001004645fc39081c4807302ec0004037800201e415d842305e900d60b382a310de19845454033aa9a06b200ec2a100523fac425801d102900b68c98621225a07fc32586e121360cf40f681c2804f50740004023a326031200bc017029d00860e485e50339005e0118000802b01e40e580108027041c8bf80f4802300340be800f02c600dc007866d2ebe002400d801509aa12340558158801b04bca0e814d029e04f4a3891c1102a5ac40294009835a03c4007917f02c500060098027035a00040a897a701f500161a38335025a5492001c067038d00060008005006a000c06d956f00660022002c0050359002601a800301b60024ab79570801300140018035257205fa002c00900a6004400681e5030e005c00280f70cd2133c0488827110e4482008c011000500360018011002e002407b8669099e02443aa817100a6156c0064017800600d400b81e5016e05f200bc009000a03dc33480350006036c0488755225e028414f801102e2) (ReplayFast.packedGroup 4 0x136494186470899005600084d90956173c95840058002016caa7848d000a011a009c02702990036000802f22fe03b2003c0010006004a002c333279d000e0038027001a0014001400d804e001c00281c70d66076a003c00d001e001c00e400d800201e40068001000e05f400a88d90011005601980010032001c0be91c1002900660328000800f000403c8007001b068c06a82b70566470454f4007800200642568569126e00340558006801b000400c8569095a24dc0068021000200642b484ad126e019c006401980020064007803a803300040128027000a00ac2ef807101f206e4bde940324a200640c491f280570004013802503ca001400b81ad01c61a8c01581a5023e071c0668035057e156c060982b033100ae35981ac800f0084003402597520002010c6b30d5207aa006c001000a003408f4007800a001c08f401182960ab2006d17f0181001e35181b4800b00040038603004e001406a81a302de4ad2002c001000e180c03c802102fa140c0028001004205f400380110ede1d8c910800d091a503c23c941b2f3d003600680390002001c2b48021045a05f2010c001000e00443b78763001a488400b8021005602b4bf0819d047e221c449802501be503c3778645250500960008049002d008600681188023053400680070ad2))) (q (ReplayFast.packedGroup 3 0x2e005800f0012058a005c1ad0026055c00b8029012e00cc00c80112a96002c40c884d01b2014c00dc017002600a488f4011802205c200cd5ed0065002634280090032080c000848d2f3e000c04e85172c1e1354257802d08f208c433d40198d0a48840038009000200360018044801300043518008800f000426c80072d12000400884fc800f00040be8011010a001c00c91c1001900660bc8012802b004c00b807d1866064a008d26700020afc011922101ae006410584d925621e6c941921d001e004c04a801f0036184c12b90e52a9e146400a85cb02fa12e446c804f036a1bbc39791dd15e60d9c00840198002) (q (ReplayFast.packedGroup 2 0xc0c7960f000d000e0029221000606bc2d58001001e0032001c0010b56001400982d1047605f404e851d0002000cb8f81c30d46101445081d4800b000c004800b020e57b4000800b00060024083800f0216005c00981051fd620544068819109a0a8415f922111b24edc00d817d01ea084c84d94d70009) (ReplayFast.packedGroup 1 0x12f0002000c086800100064a7401c80011382000e00080050006021400781af2bda0052001c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39165 : (runProg 6 (evenMask 217) (s39165,get4 s39165 0) p39165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h52 h56 h74 h85 h86 h104 h108 h116 h117
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,Z7536,(R u1 Z3 1)⟩,⟨Z821,(R (R Z4784 u8 8) u86 86),Z821,Z821⟩,⟨(R u91 Z1596 91),Z6360,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,(R (R Z7048 u10 10) u74 74),Z2471,Z2471⟩⟩,⟨⟨Z187,Z3616,Z7754,Z187⟩,⟨(R Z1039 u116 116),(R Z5078 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1808,Z6733,Z1808,Z1808⟩,⟨(R (R (R Z2803 u86 86) u117 117) u120 120),Z7165,(R (R (R Z2803 u86 86) u117 117) u120 120),(R (R (R Z2803 u86 86) u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5481 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2145 108),Z6839,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2955 57),(R (R Z7262 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4436,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1482 85),(R Z6070 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2345,Z6940,Z2345,Z2345⟩,⟨Z3206,(R Z7403 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z7566,(R u65 Z32 65)⟩,⟨Z887,(R (R Z4806 u8 8) u86 86),Z887,Z887⟩,⟨Z1640,Z6509,Z1640,Z1640⟩,⟨Z2573,(R Z7074 u104 104),Z2573,Z2573⟩⟩,⟨⟨(R Z295 u69 69),Z3666,Z7784,(R Z295 u69 69)⟩,⟨Z1114,Z5124,Z1114,Z1114⟩,⟨(R u101 Z1890 101),(R (R Z6753 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2858 u117 117),(R (R Z7187 u10 10) u74 74),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4004 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1362 27),(R Z5710 u36 36),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2209,Z6869,Z2209,Z2209⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7291 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z751,(R Z4572 u36 36),Z751,Z751⟩,⟨Z1510,(R (R Z6169 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2377,Z6976,Z2377,Z2377⟩,⟨Z3258,Z7441,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3469,(R Z7662 u104 104),Z88⟩,⟨(R Z932 u86 86),(R Z4858 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1657,Z6596,Z1657,Z1657⟩,⟨(R u52 Z2604 52),Z7109,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R Z347 u69 69),Z3742,(R Z7816 u104 104),(R Z347 u69 69)⟩,⟨(R u85 Z1186 85),(R Z5214 u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1961 37),Z6777,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R (R Z7209 u10 10) u74 74),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z650,Z4140,Z650,Z650⟩,⟨(R u91 Z1389 91),(R Z5776 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2264 108),(R Z6893 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3137 121),Z7338,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z772,Z4684,Z772,Z772⟩,⟨Z1529,(R (R Z6212 u10 10) u74 74),Z1529,Z1529⟩,⟨Z2411,Z6999,Z2411,Z2411⟩,⟨(R u56 Z3275 56),Z7476,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z139,Z3569,Z7721,Z139⟩,⟨Z992,(R Z4883 u8 8),Z992,Z992⟩,⟨Z1759,Z6684,Z1759,Z1759⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7135,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R Z401 u104 104),Z3810,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u56 Z1219 56),(R Z5375 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2064,Z6801,Z2064,Z2064⟩,⟨(R u121 Z2938 121),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z681,(R Z4256 u86 86),Z681,Z681⟩,⟨(R u91 Z1423 91),Z5976,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R (R Z6914 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3186,(R Z7371 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z801 u8 8),(R Z4757 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),(R Z6264 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2437,Z7026,Z2437,Z2437⟩,⟨Z3302,Z7510,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R Z7541 u104 104),(R u1 Z11 1)⟩,⟨Z825,(R Z4792 u8 8),Z825,Z825⟩,⟨Z1620,Z6380,Z1620,Z1620⟩,⟨(R u108 Z2480 108),Z7054,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z191,Z3633,Z7760,Z191⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),Z5085,(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨Z1815,Z6738,Z1815,Z1815⟩,⟨(R u56 Z2810 56),Z7172,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3880,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5507 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2160,Z6845,Z2160,Z2160⟩,⟨(R u121 Z2975 121),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4468,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u85 Z1493 85),Z6092,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2353 u38 38),Z6945,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3210,Z7409,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,Z7643,(R u1 Z36 1)⟩,⟨Z901,(R Z4826 u8 8),Z901,Z901⟩,⟨Z1645,Z6536,Z1645,Z1645⟩,⟨Z2585,Z7080,Z2585,Z2585⟩⟩,⟨⟨Z300,Z3690,Z7789,Z300⟩,⟨Z1158,Z5146,Z1158,Z1158⟩,⟨(R u101 Z1898 101),(R (R Z6758 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R (R Z7192 u10 10) u74 74),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4020 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1369 27),Z5736,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2252 108),Z6875,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7299 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z755,(R Z4587 u36 36),Z755,Z755⟩,⟨Z1514,(R (R Z6185 u10 10) u74 74),Z1514,Z1514⟩,⟨Z2381,Z6982,Z2381,Z2381⟩,⟨Z3263,Z7448,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z7676,(R u1 Z92 1)⟩,⟨Z936,(R (R Z4863 u8 8) u36 36),Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6606 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2641 u116 116),Z7115,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3749,Z7836,(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),Z5261,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1971 37),Z6784,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2916 57),(R (R Z7214 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,⟨(R u91 Z1393 91),(R Z5788 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2268 108),Z6899,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),(R Z7354 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨Z1536,(R (R Z6222 u10 10) u74 74),Z1536,Z1536⟩,⟨Z2417,Z7004,Z2417,Z2417⟩,⟨(R u56 Z3279 56),Z7481,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3575,Z7732,(R (R Z166 u8 8) u36 36)⟩,⟨Z1003,(R Z4891 u8 8),Z1003,Z1003⟩,⟨Z1763,Z6712,Z1763,Z1763⟩,⟨(R u37 Z2703 37),Z7140,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z405 u104 104),Z3830,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1235,(R Z5380 u36 36),Z1235,Z1235⟩,⟨(R u121 Z2096 121),Z6819,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),(R (R Z7246 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z691,Z4296,Z691,Z691⟩,⟨(R u91 Z1427 91),(R Z6000 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),Z6922,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3193,(R Z7376 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z808,(R Z4762 u8 8),Z808,Z808⟩,⟨(R u27 Z1564 27),Z6301,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2444,Z7034,Z2444,Z2444⟩,⟨(R Z3311 u120 120),Z7519,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z7552,(R u65 Z19 65)⟩,⟨Z829,(R Z4797 u8 8),Z829,Z829⟩,⟨Z1628,Z6449,Z1628,Z1628⟩,⟨(R u121 Z2523 121),Z7059,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,Z7767,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1106,(R (R Z5092 u36 36) u86 86),Z1106,Z1106⟩,⟨(R u108 Z1853 108),Z6743,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2821,(R (R Z7177 u10 10) u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z558 91),(R Z3976 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1331 u10 10),Z5606,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2193 u44 44),Z6850,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z7278 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z729,(R Z4516 u36 36),Z729,Z729⟩,⟨Z1502,(R (R Z6101 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2361,(R Z6951 u104 104),Z2361,Z2361⟩,⟨Z3234,(R Z7426 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z7649,(R u1 Z42 1)⟩,⟨Z911,(R Z4838 u8 8),Z911,Z911⟩,⟨Z1649,Z6552,Z1649,Z1649⟩,⟨(R Z2589 u116 116),Z7085,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3696,Z7796,(R Z323 u8 8)⟩,⟨(R u85 Z1176 85),(R Z5156 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1938 101),(R (R Z6763 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2869 56),(R (R Z7199 u10 10) u74 74),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z621,(R Z4040 u8 8),Z621,Z621⟩,⟨(R u91 Z1380 91),Z5752,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),Z6882,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3097 108),Z7310,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z760,Z4616,Z760,Z760⟩,⟨Z1518,(R (R Z6196 u10 10) u74 74),Z1518,Z1518⟩,⟨Z2392,Z6989,Z2392,Z2392⟩,⟨Z3267,(R Z7453 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,Z7688,(R u65 Z116 65)⟩,⟨(R u91 Z967 91),(R Z4869 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,(R Z6620 u104 104),Z1712,Z1712⟩,⟨Z2646,Z7122,Z2646,Z2646⟩⟩,⟨⟨Z384,Z3756,Z7846,Z384⟩,⟨Z1201,(R (R Z5317 u36 36) u86 86),Z1201,Z1201⟩,⟨(R u101 Z1995 101),Z6791,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4188,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),Z5872,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2272 108),(R (R Z6903 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3173,Z7360,Z3173,Z3173⟩⟩,⟨⟨Z781,(R Z4740 u8 8),Z781,Z781⟩,⟨Z1545,(R (R Z6229 u10 10) u74 74),Z1545,Z1545⟩,⟨Z2427,(R Z7010 u104 104),Z2427,Z2427⟩,⟨Z3283,Z7488,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z175,Z3591,Z7738,Z175⟩,⟨Z1018,(R Z4902 u8 8),Z1018,Z1018⟩,⟨(R Z1788 u36 36),(R Z6723 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2766 56),(R Z7146 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3859,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1250 u86 86) u120 120),Z5417,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u121 Z2109 121),Z6824,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,(R (R Z7251 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z705,(R Z4324 u86 86),Z705,Z705⟩,⟨Z1446,Z6028,Z1446,Z1446⟩,⟨(R u101 Z2320 101),Z6927,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3197,Z7387,Z3197,Z3197⟩⟩,⟨⟨Z813,(R Z4767 u8 8),Z813,Z813⟩,⟨(R u27 Z1572 27),(R Z6320 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2451,(R (R Z7038 u10 10) u74 74),Z2451,Z2451⟩,⟨(R Z3315 u120 120),Z7525,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z7558,(R u65 Z25 65)⟩,⟨(R u65 Z866 65),(R (R Z4801 u8 8) u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1632,(R Z6464 u104 104),Z1632,Z1632⟩,⟨(R u52 Z2553 52),Z7068,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3651,(R Z7773 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,(R Z5100 u86 86),Z1110,Z1110⟩,⟨(R u37 Z1880 37),(R (R Z6748 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2853 u117 117) u120 120),(R (R Z7182 u10 10) u74 74),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z3988 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1355,Z5650,Z1355,Z1355⟩,⟨(R u108 Z2201 108),(R Z6858 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2998,(R (R Z7284 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z742,Z4548,Z742,Z742⟩,⟨Z1506,Z6125,Z1506,Z1506⟩,⟨Z2369,Z6957,Z2369,Z2369⟩,⟨Z3246,Z7432,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3449,Z7655,(R u65 Z65 65)⟩,⟨Z925,(R Z4850 u8 8),Z925,Z925⟩,⟨Z1653,(R Z6570 u104 104),Z1653,Z1653⟩,⟨(R Z2593 u116 116),Z7090,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z332,Z3716,(R Z7807 u104 104),Z332⟩,⟨Z1181,Z5191,Z1181,Z1181⟩,⟨(R Z1957 u104 104),Z6770,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2873 56),(R (R Z7204 u10 10) u74 74),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z642,(R Z4084 u36 36),Z642,Z642⟩,⟨(R u91 Z1384 91),(R Z5769 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2260 108),Z6887,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3110 57),Z7333,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z765,Z4664,Z765,Z765⟩,⟨Z1523,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1523,Z1523⟩,⟨Z2405,(R Z6993 u104 104),Z2405,Z2405⟩,⟨Z3271,(R Z7465 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,Z7699,(R u65 Z126 65)⟩,⟨(R u91 Z979 91),(R Z4877 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),(R Z6628 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z7129 u104 104),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨Z391,Z3763,Z391,Z391⟩,⟨(R u56 Z1210 56),(R Z5363 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1999 101),Z6796,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),(R (R Z7236 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z674,Z4224,Z674,Z674⟩,⟨(R u27 Z1402 27),(R (R Z5964 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R (R Z6908 u10 10) u74 74),Z2276,Z2276⟩,⟨Z3181,Z7365,Z3181,Z3181⟩⟩,⟨⟨Z790,(R (R Z4753 u8 8) u86 86),Z790,Z790⟩,⟨(R Z1550 u86 86),Z6237,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2432,(R Z7015 u104 104),Z2432,Z2432⟩,⟨Z3294,(R Z7504 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z183,Z3602,(R Z7743 u104 104),Z183⟩,⟨Z1029,Z5005,Z1029,Z1029⟩,⟨Z1797,Z6729,Z1797,Z1797⟩,⟨Z2796,Z7160,Z2796,Z2796⟩⟩,⟨⟨(R u27 Z515 27),Z3864,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1254,(R Z5443 u86 86),Z1254,Z1254⟩,⟨(R Z2138 u44 44),Z6830,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7256 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z712,(R Z4348 u86 86),Z712,Z712⟩,⟨(R Z1472 u21 21),Z6048,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2330,Z6935,Z2330,Z2330⟩,⟨Z3201,Z7396,Z3201,Z3201⟩⟩,⟨⟨Z817,(R Z4776 u8 8),Z817,Z817⟩,⟨(R u91 Z1586 91),Z6344,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2464,(R (R Z7043 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3321,Z7530,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3340,Z7537,(R u1 Z5 1)⟩,⟨Z822,(R Z4785 u8 8),Z822,Z822⟩,⟨(R u91 Z1597 91),(R Z6371 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2473 108),(R (R Z7050 u10 10) u74 74),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z188,Z3619,Z7756,Z188⟩,⟨(R Z1040 u116 116),Z5081,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1812,Z6734,Z1812,Z1812⟩,⟨(R (R Z2804 u86 86) u117 117),Z7166,(R (R Z2804 u86 86) u117 117),(R (R Z2804 u86 86) u117 117)⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5487 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2154 108),(R Z6840 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2956 57),(R (R Z7263 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4444,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1483,(R Z6072 u104 104),Z1483,Z1483⟩,⟨Z2348,Z6941,Z2348,Z2348⟩,⟨Z3207,Z7405,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,Z7633,(R u65 Z33 65)⟩,⟨Z894,(R (R Z4807 u8 8) u86 86),Z894,Z894⟩,⟨Z1641,Z6510,Z1641,Z1641⟩,⟨Z2574,Z7076,Z2574,Z2574⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3668,Z7785,(R (R Z296 u69 69) u86 86)⟩,⟨Z1115,Z5127,Z1115,Z1115⟩,⟨(R u101 Z1891 101),(R (R Z6754 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R (R Z7188 u10 10) u74 74),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4008 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1363 27),(R Z5716 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,Z6871,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7292 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z752,(R Z4580 u36 36),Z752,Z752⟩,⟨Z1511,(R (R Z6173 u10 10) u74 74),Z1511,Z1511⟩,⟨Z2378,Z6977,Z2378,Z2378⟩,⟨Z3259,Z7442,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3470,(R Z7665 u104 104),(R u1 Z89 1)⟩,⟨Z933,(R (R Z4860 u8 8) u36 36),Z933,Z933⟩,⟨Z1658,Z6598,Z1658,Z1658⟩,⟨Z2620,(R Z7110 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R Z348 u69 69),Z3743,(R Z7817 u104 104),(R Z348 u69 69)⟩,⟨(R u85 Z1187 85),(R Z5215 u86 86),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1962 37),Z6778,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R (R Z7210 u10 10) u74 74),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z654,Z4148,Z654,Z654⟩,⟨(R u91 Z1390 91),(R Z5778 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2265 108),Z6895,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3138 121),Z7340,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z773,Z4688,Z773,Z773⟩,⟨Z1530,(R (R Z6213 u10 10) u74 74),Z1530,Z1530⟩,⟨Z2412,Z7000,Z2412,Z2412⟩,⟨Z3276,Z7477,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7724,Z141⟩,⟨(R u52 Z999 52),(R Z4886 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1760,Z6703,Z1760,Z1760⟩,⟨(R u52 Z2662 52),Z7136,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z402 u104 104),Z3811,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1222 u8 8),(R Z5376 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2067 57),Z6803,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),(R (R Z7242 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z685,Z4264,Z685,Z685⟩,⟨(R u91 Z1424 91),Z5984,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),(R (R Z6915 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3187,(R Z7372 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4758 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1558 27),Z6269,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2438,Z7028,Z2438,Z2438⟩,⟨Z3303,Z7512,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R Z7543 u104 104),(R u1 Z15 1)⟩,⟨Z826,(R Z4793 u8 8),Z826,Z826⟩,⟨Z1621,Z6384,Z1621,Z1621⟩,⟨(R Z2485 u104 104),Z7056,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z192,Z3635,Z7761,Z192⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R Z5089 u86 86),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨Z1817,Z6739,Z1817,Z1817⟩,⟨(R u56 Z2811 56),(R (R Z7173 u10 10) u74 74),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,(R Z5550 u36 36),Z1307,Z1307⟩,⟨(R Z2168 u74 74),Z6846,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2976 121),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,(R Z4476 u36 36),Z724,Z724⟩,⟨Z1496,Z6096,Z1496,Z1496⟩,⟨(R Z2355 u38 38),Z6947,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,Z7410,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R Z7644 u104 104),(R u1 Z38 1)⟩,⟨Z906,(R Z4827 u8 8),Z906,Z906⟩,⟨Z1646,(R Z6538 u104 104),Z1646,Z1646⟩,⟨Z2586,Z7081,Z2586,Z2586⟩⟩,⟨⟨Z317,Z3691,Z7790,Z317⟩,⟨(R Z1170 u21 21),(R Z5151 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z6759 u10 10) u74 74),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R (R Z7193 u10 10) u74 74),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4024 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1377 27),Z5737,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),Z6876,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3075 u44 44),Z7304,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z757,(R Z4588 u36 36),Z757,Z757⟩,⟨Z1515,(R (R Z6188 u10 10) u74 74),Z1515,Z1515⟩,⟨Z2382,Z6983,Z2382,Z2382⟩,⟨Z3264,Z7450,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z7679,(R u1 Z101 1)⟩,⟨(R u27 Z941 27),(R (R Z4865 u8 8) u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6608 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2642 u116 116),Z7116,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z380,Z3750,Z7840,Z380⟩,⟨Z1193,(R Z5271 u36 36),Z1193,Z1193⟩,⟨(R u37 Z1972 37),Z6787,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2917 57),(R (R Z7227 u10 10) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4172,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z5829,Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z6900,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3155 u117 117),Z7356,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z777,Z4724,Z777,Z777⟩,⟨Z1538,(R (R Z6224 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2418,Z7006,Z2418,Z2418⟩,⟨Z3280,Z7482,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3577,(R Z7733 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R u52 Z1005 52),(R Z4892 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1765,(R (R Z6714 u10 10) u74 74),Z1765,Z1765⟩,⟨(R Z2722 u21 21),Z7142,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z406,Z3841,Z406,Z406⟩,⟨Z1244,(R Z5381 u36 36),Z1244,Z1244⟩,⟨(R u121 Z2100 121),Z6820,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),(R (R Z7247 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z699,Z4304,Z699,Z699⟩,⟨(R u91 Z1428 91),Z6008,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),Z6923,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3194,Z7383,Z3194,Z3194⟩⟩,⟨⟨Z809,(R Z4763 u8 8),Z809,Z809⟩,⟨(R u27 Z1565 27),Z6305,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2445,Z7035,Z2445,Z2445⟩,⟨(R Z3312 u120 120),Z7520,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z7554,(R u65 Z21 65)⟩,⟨Z830,(R Z4798 u8 8),Z830,Z830⟩,⟨Z1629,Z6456,Z1629,Z1629⟩,⟨(R u121 Z2529 121),(R Z7060 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,Z7768,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1107,(R Z5093 u86 86),Z1107,Z1107⟩,⟨(R u108 Z1859 108),Z6745,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2849,(R (R Z7178 u10 10) u74 74),Z2849,Z2849⟩⟩,⟨⟨Z560,(R Z3979 u8 8),Z560,Z560⟩,⟨Z1344,(R Z5616 u36 36),Z1344,Z1344⟩,⟨(R Z2194 u44 44),Z6851,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z732,Z4528,Z732,Z732⟩,⟨Z1503,(R (R Z6104 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2362,Z6953,Z2362,Z2362⟩,⟨Z3239,Z7428,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,Z7650,(R u1 Z45 1)⟩,⟨Z913,(R Z4843 u8 8),Z913,Z913⟩,⟨Z1650,Z6562,Z1650,Z1650⟩,⟨(R Z2590 u116 116),Z7086,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3708,(R Z7803 u104 104),(R Z324 u8 8)⟩,⟨(R u85 Z1177 85),Z5177,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1939 101),Z6765,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z7200 u10 10) u74 74),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z630,(R Z4044 u8 8),Z630,Z630⟩,⟨(R u91 Z1381 91),(R Z5760 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),Z6883,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3100 u116 116),(R Z7312 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z761,Z4624,Z761,Z761⟩,⟨Z1519,(R (R Z6197 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2401,Z6990,Z2401,Z2401⟩,⟨Z3268,Z7460,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,Z7691,(R u65 Z117 65)⟩,⟨(R u91 Z971 91),(R Z4870 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6621 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7123,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨Z385,Z3757,Z7847,Z385⟩,⟨Z1202,(R Z5320 u86 86),Z1202,Z1202⟩,⟨(R u101 Z1996 101),Z6792,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),(R (R Z7232 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4195 u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z5886 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2273 108),(R (R Z6905 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3174,Z7361,Z3174,Z3174⟩⟩,⟨⟨Z783,(R (R Z4741 u8 8) u36 36),Z783,Z783⟩,⟨(R Z1547 u86 86),(R (R Z6230 u10 10) u74 74),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2429,(R Z7011 u104 104),Z2429,Z2429⟩,⟨(R u56 Z3284 56),Z7501,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z178,Z3593,Z7739,Z178⟩,⟨Z1021,Z4910,Z1021,Z1021⟩,⟨(R Z1789 u36 36),Z6725,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2768 56),(R Z7147 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5431 u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2112,Z6826,Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R (R Z7252 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,(R Z4328 u86 86),Z706,Z706⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z6929,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3198,Z7389,Z3198,Z3198⟩⟩,⟨⟨Z814,(R Z4768 u8 8),Z814,Z814⟩,⟨(R u91 Z1580 91),Z6325,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2455,(R (R Z7039 u10 10) u74 74),Z2455,Z2455⟩,⟨(R Z3316 u120 120),Z7526,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,Z7560,(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4802 u8 8) u86 86),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1634,Z6469,Z1634,Z1634⟩,⟨(R u52 Z2554 52),Z7070,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3661,(R Z7774 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,Z5115,Z1111,Z1111⟩,⟨(R u37 Z1885 37),(R (R Z6749 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R Z7183 u10 10) u74 74),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z3992 u8 8) u86 86),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1356 u74 74),Z5651,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2203 108),(R Z6860 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7285 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z744,Z4552,Z744,Z744⟩,⟨Z1507,Z6145,Z1507,Z1507⟩,⟨Z2371,Z6972,Z2371,Z2371⟩,⟨Z3251,Z7434,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,Z7657,(R u65 Z67 65)⟩,⟨Z929,(R Z4852 u8 8),Z929,Z929⟩,⟨Z1654,(R Z6572 u104 104),Z1654,Z1654⟩,⟨Z2594,Z7092,Z2594,Z2594⟩⟩,⟨⟨Z334,Z3718,(R Z7810 u104 104),Z334⟩,⟨Z1182,(R Z5193 u86 86),Z1182,Z1182⟩,⟨Z1958,(R Z6771 u104 104),Z1958,Z1958⟩,⟨(R u56 Z2874 56),(R (R Z7205 u10 10) u74 74),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z643,Z4088,Z643,Z643⟩,⟨(R u91 Z1385 91),(R Z5772 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2261 108),Z6889,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3112 57),Z7334,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4668,Z768,Z768⟩,⟨Z1524,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1524,Z1524⟩,⟨Z2406,Z6995,Z2406,Z2406⟩,⟨(R u56 Z3272 56),(R Z7466 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,Z7703,(R u65 Z127 65)⟩,⟨(R u91 Z980 91),(R Z4880 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1750,Z6661,Z1750,Z1750⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7131,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨Z393,Z3784,Z393,Z393⟩,⟨Z1212,Z5366,Z1212,Z1212⟩,⟨(R u101 Z2000 101),Z6797,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R (R Z7237 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,Z4228,Z675,Z675⟩,⟨(R u27 Z1404 27),Z5968,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3182,Z7367,Z3182,Z3182⟩⟩,⟨⟨Z793,(R Z4754 u8 8),Z793,Z793⟩,⟨(R Z1551 u86 86),Z6245,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2433,Z7022,Z2433,Z2433⟩,⟨Z3296,Z7506,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z184,Z3603,(R Z7745 u104 104),Z184⟩,⟨Z1032,(R Z5020 u36 36),Z1032,Z1032⟩,⟨Z1798,Z6730,Z1798,Z1798⟩,⟨(R (R Z2800 u117 117) u120 120),Z7161,(R (R Z2800 u117 117) u120 120),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5452 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6833,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2951 57),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z713,(R Z4360 u86 86),Z713,Z713⟩,⟨(R u85 Z1475 85),Z6056,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2333,Z6936,Z2333,Z2333⟩,⟨Z3202,Z7399,Z3202,Z3202⟩⟩,⟨⟨Z818,(R Z4777 u8 8),Z818,Z818⟩,⟨(R u91 Z1590 91),Z6356,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,(R (R Z7044 u10 10) u74 74),Z2465,Z2465⟩,⟨Z3322,(R Z7531 u104 104),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7538,(R u1 Z9 1)⟩,⟨Z823,(R Z4788 u8 8),Z823,Z823⟩,⟨(R u91 Z1598 91),(R Z6372 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2474 108),(R (R Z7051 u10 10) u74 74),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z189,Z3620,Z7757,Z189⟩,⟨(R Z1041 u116 116),Z5082,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1813,Z6736,Z1813,Z1813⟩,⟨Z2806,Z7170,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),Z3878,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5489 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2155 108),Z6842,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2973 121),(R (R Z7264 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z721,Z4448,Z721,Z721⟩,⟨(R u85 Z1487 85),Z6080,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2350 u38 38),Z6943,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3208,Z7406,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,Z7638,(R (R u65 Z34 65) u69 69)⟩,⟨Z896,(R (R Z4810 u8 8) u86 86),Z896,Z896⟩,⟨Z1642,Z6512,Z1642,Z1642⟩,⟨Z2577,Z7077,Z2577,Z2577⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3670,Z7786,(R (R Z297 u69 69) u86 86)⟩,⟨(R Z1117 u21 21),(R Z5138 u36 36),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1894 101),(R (R Z6755 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2862 56),(R (R Z7190 u10 10) u74 74),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z608,(R (R Z4012 u8 8) u36 36),Z608,Z608⟩,⟨(R u27 Z1367 27),Z5732,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2222,Z6872,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7293,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z753,(R Z4584 u36 36),Z753,Z753⟩,⟨Z1512,(R (R Z6174 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2379,Z6979,Z2379,Z2379⟩,⟨Z3260,(R Z7445 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3472,Z7673,(R u1 Z90 1)⟩,⟨(R Z934 u86 86),(R (R Z4861 u8 8) u36 36),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6600,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,Z7112,Z2632,Z2632⟩⟩,⟨⟨(R Z349 u69 69),Z3745,Z7834,(R Z349 u69 69)⟩,⟨(R u85 Z1188 85),(R Z5219 u86 86),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1969 37),Z6779,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2879 56),(R (R Z7212 u10 10) u74 74),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,⟨(R u91 Z1391 91),(R Z5780 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2266 108),Z6896,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3143 121),Z7341,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z774,Z4700,Z774,Z774⟩,⟨Z1532,(R (R Z6216 u10 10) u74 74),Z1532,Z1532⟩,⟨Z2414,(R Z7001 u104 104),Z2414,Z2414⟩,⟨Z3277,Z7478,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3572,Z7725,(R (R Z163 u8 8) u36 36)⟩,⟨Z1001,(R Z4887 u8 8),Z1001,Z1001⟩,⟨Z1761,Z6704,Z1761,Z1761⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7137 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R Z403 u104 104),Z3816,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1232,(R Z5377 u36 36),Z1232,Z1232⟩,⟨(R u57 Z2076 57),Z6804,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),(R (R Z7243 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z686,(R Z4276 u36 36),Z686,Z686⟩,⟨(R u91 Z1425 91),Z5996,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),(R (R Z6916 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3188,(R Z7374 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z805,(R Z4759 u8 8),Z805,Z805⟩,⟨(R u27 Z1559 27),Z6293,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2439,Z7029,Z2439,Z2439⟩,⟨Z3306,Z7516,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R Z7544 u104 104),(R u1 Z16 1)⟩,⟨Z827,(R Z4794 u8 8),Z827,Z827⟩,⟨Z1622,Z6392,Z1622,Z1622⟩,⟨(R u57 Z2493 57),Z7057,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z193,Z3637,Z7762,Z193⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R Z5090 u86 86),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u108 Z1846 108),(R Z6740 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2813 56),(R (R Z7174 u10 10) u74 74),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3883,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1329,Z5587,Z1329,Z1329⟩,⟨Z2170,Z6847,Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,Z4508,Z726,Z726⟩,⟨Z1500,Z6098,Z1500,Z1500⟩,⟨Z2358,Z6948,Z2358,Z2358⟩,⟨Z3219,Z7424,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7646,(R u1 Z39 1)⟩,⟨Z907,(R (R Z4828 u8 8) u36 36),Z907,Z907⟩,⟨Z1647,(R Z6540 u104 104),Z1647,Z1647⟩,⟨Z2587,Z7083,Z2587,Z2587⟩⟩,⟨⟨(R Z321 u8 8),Z3692,Z7794,(R Z321 u8 8)⟩,⟨Z1173,(R Z5152 u36 36),Z1173,Z1173⟩,⟨(R u101 Z1936 101),(R (R Z6761 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4028 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1378 91),Z5750,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2254 108),Z6877,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3090 108),Z7308,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨Z1516,(R (R Z6189 u10 10) u74 74),Z1516,Z1516⟩,⟨Z2388,Z6986,Z2388,Z2388⟩,⟨Z3265,Z7451,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z113,Z3495,Z7680,Z113⟩,⟨(R u27 Z954 27),(R (R Z4866 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6610 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2644 u116 116),Z7118,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z381,Z3752,Z7841,Z381⟩,⟨Z1194,(R Z5276 u36 36),Z1194,Z1194⟩,⟨(R u37 Z1973 37),Z6788,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2924 57),(R (R Z7228 u10 10) u74 74),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4180,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),Z5850,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2270 108),(R (R Z6901 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,Z7357,Z3158,Z3158⟩⟩,⟨⟨Z778,Z4728,Z778,Z778⟩,⟨Z1539,(R (R Z6225 u10 10) u74 74),Z1539,Z1539⟩,⟨Z2420,Z7007,Z2420,Z2420⟩,⟨(R u56 Z3281 56),Z7486,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z173,Z3579,Z7735,Z173⟩,⟨(R u52 Z1008 52),(R Z4895 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1786 u36 36),Z6719,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z7143,Z2753,Z2753⟩⟩,⟨⟨(R Z429 u10 10),Z3854,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1248 u86 86),Z5401,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u121 Z2102 121),(R Z6821 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),(R (R Z7248 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z700,Z4308,Z700,Z700⟩,⟨(R u91 Z1429 91),Z6024,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),(R Z6924 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3195,Z7385,Z3195,Z3195⟩⟩,⟨⟨Z811,(R Z4765 u8 8),Z811,Z811⟩,⟨(R u27 Z1566 27),Z6308,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2449,Z7036,Z2449,Z2449⟩,⟨Z3313,Z7522,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7555,(R u65 Z22 65)⟩,⟨(R u65 Z859 65),(R (R Z4799 u8 8) u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1630,Z6460,Z1630,Z1630⟩,⟨(R Z2537 u117 117),Z7062,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z247,Z3644,(R Z7770 u104 104),Z247⟩,⟨Z1108,(R Z5095 u86 86),Z1108,Z1108⟩,⟨(R (R Z1867 u104 104) u116 116),Z6746,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2850,(R (R Z7179 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z565,(R Z3980 u8 8),Z565,Z565⟩,⟨Z1351,Z5636,Z1351,Z1351⟩,⟨(R u108 Z2197 108),Z6855,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨Z1504,Z6112,Z1504,Z1504⟩,⟨Z2365,Z6954,Z2365,Z2365⟩,⟨Z3240,Z7429,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3443,(R Z7652 u104 104),(R u65 Z62 65)⟩,⟨Z918,(R Z4847 u8 8),Z918,Z918⟩,⟨Z1651,Z6564,Z1651,Z1651⟩,⟨(R Z2591 u116 116),(R Z7087 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z326,Z3710,(R Z7805 u104 104),Z326⟩,⟨(R u85 Z1178 85),Z5180,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1940 101),Z6767,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z7201 u10 10) u74 74),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z639,(R Z4048 u8 8),Z639,Z639⟩,⟨(R u91 Z1382 91),(R Z5767 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2258 108),(R (R Z6884 u10 10) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,Z7314,Z3105,Z3105⟩⟩,⟨⟨Z763,Z4648,Z763,Z763⟩,⟨Z1520,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1520,Z1520⟩,⟨Z2403,Z6991,Z2403,Z2403⟩,⟨(R u56 Z3269 56),(R Z7462 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7692,(R u65 Z118 65)⟩,⟨(R u91 Z973 91),(R Z4874 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6624 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u52 Z2649 52),Z7126,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z387,Z3758,Z7848,Z387⟩,⟨(R u56 Z1205 56),Z5333,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1997 101),Z6794,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),(R (R Z7233 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨(R u27 Z1400 27),Z5960,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),(R (R Z6906 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3178,(R Z7362 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z784,(R Z4751 u8 8),Z784,Z784⟩,⟨(R Z1548 u86 86),(R (R Z6232 u10 10) u74 74),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2430,(R Z7013 u104 104),Z2430,Z2430⟩,⟨Z3291,Z7502,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z181,Z3596,Z7740,Z181⟩,⟨Z1026,Z4914,Z1026,Z1026⟩,⟨Z1791,Z6726,Z1791,Z1791⟩,⟨Z2771,(R Z7151 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z455 u74 74),Z3861,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1252 u120 120),(R Z5432 u86 86),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2117,Z6827,Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R (R Z7254 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z707,(R (R Z4332 u36 36) u86 86),Z707,Z707⟩,⟨(R Z1469 u21 21),(R (R Z6036 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2325,Z6932,Z2325,Z2325⟩,⟨Z3199,Z7391,Z3199,Z3199⟩⟩,⟨⟨Z815,(R (R Z4769 u8 8) u86 86),Z815,Z815⟩,⟨(R u91 Z1584 91),Z6328,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2458 u44 44),(R (R Z7041 u10 10) u74 74),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3317,Z7528,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z7564,(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1635,Z6481,Z1635,Z1635⟩,⟨(R u52 Z2557 52),Z7071,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3663,(R Z7775 u104 104),(R Z272 u38 38)⟩,⟨Z1112,Z5116,Z1112,Z1112⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6750 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2855 u117 117) u120 120),(R (R Z7185 u10 10) u74 74),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R Z590 u44 44),(R Z3996 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1357 u74 74),Z5661,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2205 108),(R Z6861 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7286 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z747,(R Z4564 u36 36),Z747,Z747⟩,⟨Z1508,Z6160,Z1508,Z1508⟩,⟨Z2374,Z6973,Z2374,Z2374⟩,⟨Z3252,Z7438,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z7658,(R u65 Z68 65)⟩,⟨(R Z930 u86 86),(R Z4856 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1655,Z6580,Z1655,Z1655⟩,⟨(R u52 Z2597 52),Z7094,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z336,Z3719,(R Z7811 u104 104),Z336⟩,⟨Z1183,(R Z5211 u86 86),Z1183,Z1183⟩,⟨(R u37 Z1959 37),Z6774,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2875 56),(R (R Z7206 u10 10) u74 74),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,⟨(R u91 Z1387 91),(R Z5773 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2262 108),Z6891,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R Z7335 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4672,Z770,Z770⟩,⟨Z1525,(R (R Z6209 u10 10) u74 74),Z1525,Z1525⟩,⟨Z2408,Z6996,Z2408,Z2408⟩,⟨(R u56 Z3273 56),(R Z7467 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z7718,(R u65 Z129 65)⟩,⟨(R u91 Z982 91),(R Z4881 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,Z6663,Z1752,Z1752⟩,⟨(R u52 Z2656 52),Z7132,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z396,Z3799,Z396,Z396⟩,⟨(R u56 Z1214 56),Z5370,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2009 u104 104),(R Z6798 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2936 121),(R (R Z7238 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z679,Z4248,Z679,Z679⟩,⟨(R u91 Z1421 91),Z5969,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2281 37),(R (R Z6911 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3183,Z7368,Z3183,Z3183⟩⟩,⟨⟨Z796,(R Z4755 u8 8),Z796,Z796⟩,⟨(R Z1552 u86 86),Z6247,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2434,Z7024,Z2434,Z2434⟩,⟨Z3297,Z7507,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z185,Z3613,(R Z7746 u104 104),Z185⟩,⟨(R Z1037 u116 116),Z5066,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1799,(R (R Z6731 u10 10) u74 74),Z1799,Z1799⟩,⟨(R (R (R Z2801 u86 86) u117 117) u120 120),Z7162,(R (R (R Z2801 u86 86) u117 117) u120 120),(R (R (R Z2801 u86 86) u117 117) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5462 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6834,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7259 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,(R Z4364 u86 86),Z717,Z717⟩,⟨Z1477,Z6060,Z1477,Z1477⟩,⟨Z2341,Z6937,Z2341,Z2341⟩,⟨Z3203,Z7400,Z3203,Z3203⟩⟩,⟨⟨Z819,(R Z4782 u8 8),Z819,Z819⟩,⟨(R u91 Z1591 91),Z6357,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2467 108),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3326,Z7533,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3343,(R Z7540 u104 104),(R u1 Z10 1)⟩,⟨Z824,(R (R Z4789 u8 8) u36 36),Z824,Z824⟩,⟨Z1606,Z6377,Z1606,Z1606⟩,⟨Z2477,(R (R Z7052 u10 10) u74 74),Z2477,Z2477⟩⟩,⟨⟨Z190,Z3632,Z7758,Z190⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5083,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨Z1814,Z6737,Z1814,Z1814⟩,⟨(R u56 Z2807 56),Z7171,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3879,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5493 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2157 108),Z6843,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4460,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u85 Z1488 85),Z6084,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2351 u38 38),Z6944,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3209,Z7408,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3403,Z7640,Z35⟩,⟨Z898,(R (R Z4811 u8 8) u86 86),Z898,Z898⟩,⟨Z1644,Z6525,Z1644,Z1644⟩,⟨Z2584,Z7079,Z2584,Z2584⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3689,Z7788,(R (R Z298 u69 69) u86 86)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R u101 Z1895 101),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2863 56),(R (R Z7191 u10 10) u74 74),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4016 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1368 27),Z5735,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2250 108),Z6873,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7297,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z754,(R Z4585 u36 36),Z754,Z754⟩,⟨Z1513,(R (R Z6177 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2380,Z6980,Z2380,Z2380⟩,⟨Z3262,Z7447,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3475,Z7675,(R u1 Z91 1)⟩,⟨(R Z935 u86 86),(R (R Z4862 u8 8) u36 36),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6605 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z7113,Z2639,Z2639⟩⟩,⟨⟨(R Z350 u69 69),Z3746,Z7835,(R Z350 u69 69)⟩,⟨(R u85 Z1189 85),(R Z5221 u86 86),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1970 37),Z6782,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2915 57),(R (R Z7213 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z657,Z4160,Z657,Z657⟩,⟨(R u91 Z1392 91),(R Z5782 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2267 108),Z6898,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3144 121),Z7343,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z775,Z4704,Z775,Z775⟩,⟨Z1533,(R (R Z6221 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2416,Z7003,Z2416,Z2416⟩,⟨(R u56 Z3278 56),Z7480,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3574,Z7730,(R (R Z164 u8 8) u36 36)⟩,⟨(R u52 Z1002 52),(R Z4888 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1762,Z6709,Z1762,Z1762⟩,⟨(R u52 (R Z2671 u36 36) 52),Z7139,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩⟩,⟨⟨(R Z404 u104 104),Z3823,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1233,(R Z5379 u36 36),Z1233,Z1233⟩,⟨(R u121 Z2093 121),Z6805,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),(R (R Z7245 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z687,Z4292,Z687,Z687⟩,⟨(R u91 Z1426 91),(R Z5998 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z6918,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,(R Z7375 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z806,(R Z4761 u8 8),Z806,Z806⟩,⟨(R u27 Z1560 27),Z6296,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2443,Z7030,Z2443,Z2443⟩,⟨Z3309,Z7517,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R Z7545 u104 104),(R u1 Z18 1)⟩,⟨Z828,(R Z4796 u8 8),Z828,Z828⟩,⟨Z1626,Z6399,Z1626,Z1626⟩,⟨(R u121 Z2516 121),Z7058,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3639,Z7766,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5091 u86 86),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1848,Z6742,Z1848,Z1848⟩,⟨(R u56 Z2815 56),(R (R Z7176 u10 10) u74 74),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3886,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1330 u10 10),Z5596,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2191 u44 44),(R Z6848 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2978 121),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,Z4512,Z728,Z728⟩,⟨Z1501,Z6100,Z1501,Z1501⟩,⟨Z2359,Z6949,Z2359,Z2359⟩,⟨Z3233,Z7425,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z7647,(R u1 Z41 1)⟩,⟨Z908,(R Z4836 u8 8),Z908,Z908⟩,⟨Z1648,Z6548,Z1648,Z1648⟩,⟨(R Z2588 u116 116),Z7084,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3694,Z7795,(R Z322 u8 8)⟩,⟨(R u85 Z1175 85),(R Z5154 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1937 101),(R (R Z6762 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2867 56),(R (R Z7196 u10 10) u74 74),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z618,(R Z4032 u8 8),Z618,Z618⟩,⟨(R u91 Z1379 91),Z5751,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2255 108),Z6881,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3094 108),Z7309,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z759,Z4596,Z759,Z759⟩,⟨Z1517,(R (R Z6192 u10 10) u74 74),Z1517,Z1517⟩,⟨Z2389,Z6987,Z2389,Z2389⟩,⟨(R u56 Z3266 56),Z7452,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,Z7685,(R u65 Z115 65)⟩,⟨(R u91 Z964 91),(R (R Z4867 u8 8) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6612 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2645 u116 116),Z7119,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z382,Z3754,Z7842,Z382⟩,⟨Z1199,(R Z5316 u86 86),Z1199,Z1199⟩,⟨(R u37 Z1974 37),Z6790,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R (R Z7229 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4184,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1396 27),Z5851,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2271 108),(R (R Z6902 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3172,Z7359,Z3172,Z3172⟩⟩,⟨⟨Z780,Z4732,Z780,Z780⟩,⟨Z1542,(R (R Z6228 u10 10) u74 74),Z1542,Z1542⟩,⟨Z2424,Z7008,Z2424,Z2424⟩,⟨(R u56 Z3282 56),Z7487,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z174,Z3589,Z7736,Z174⟩,⟨Z1016,(R Z4901 u8 8),Z1016,Z1016⟩,⟨(R Z1787 u36 36),Z6722,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2764 56),Z7144,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5415,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u121 Z2106 121),Z6823,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,(R Z4320 u86 86),Z701,Z701⟩,⟨(R u91 Z1430 91),Z6026,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),Z6926,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3196,Z7386,Z3196,Z3196⟩⟩,⟨⟨Z812,(R Z4766 u8 8),Z812,Z812⟩,⟨(R u27 Z1570 27),(R Z6317 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2450,(R (R Z7037 u10 10) u74 74),Z2450,Z2450⟩,⟨(R Z3314 u120 120),(R Z7523 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,Z7556,(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4800 u8 8) u86 86),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1631,(R Z6461 u104 104),Z1631,Z1631⟩,⟨Z2541,Z7063,Z2541,Z2541⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3645,(R Z7771 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,(R Z5097 u86 86),Z1109,Z1109⟩,⟨(R u37 Z1879 37),Z6747,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2852,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z582,(R Z3984 u8 8),Z582,Z582⟩,⟨(R Z1354 u74 74),Z5637,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2198 108),(R Z6857 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2982 121),(R (R Z7282 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z739,Z4544,Z739,Z739⟩,⟨Z1505,Z6113,Z1505,Z1505⟩,⟨Z2367,Z6956,Z2367,Z2367⟩,⟨Z3245,Z7431,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,Z7654,(R u65 Z64 65)⟩,⟨Z924,(R (R Z4849 u8 8) u36 36),Z924,Z924⟩,⟨Z1652,Z6568,Z1652,Z1652⟩,⟨Z2592,Z7089,Z2592,Z2592⟩⟩,⟨⟨Z331,Z3713,(R Z7806 u104 104),Z331⟩,⟨Z1180,Z5184,Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z6769,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R Z7203 u10 10) u74 74),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z640,Z4052,Z640,Z640⟩,⟨(R u91 Z1383 91),(R Z5768 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),Z6886,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),Z7315,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4652,Z764,Z764⟩,⟨Z1521,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1521,Z1521⟩,⟨Z2404,Z6992,Z2404,Z2404⟩,⟨Z3270,(R Z7463 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,Z7695,(R u65 Z125 65)⟩,⟨(R u91 Z977 91),(R Z4876 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6625 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u52 Z2651 52),Z7128,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z390,Z3762,Z7852,Z390⟩,⟨(R u56 Z1208 56),(R Z5342 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1998 101),Z6795,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R (R Z7235 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z673,Z4220,Z673,Z673⟩,⟨(R u27 Z1401 27),(R (R Z5961 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),(R (R Z6907 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3180,Z7364,Z3180,Z3180⟩⟩,⟨⟨Z787,(R Z4752 u8 8),Z787,Z787⟩,⟨Z1549,Z6233,Z1549,Z1549⟩,⟨Z2431,(R Z7014 u104 104),Z2431,Z2431⟩,⟨Z3293,Z7503,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z182,Z3599,(R Z7742 u104 104),Z182⟩,⟨Z1027,(R Z4922 u86 86),Z1027,Z1027⟩,⟨Z1796,Z6728,Z1796,Z1796⟩,⟨(R Z2778 u38 38),Z7158,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5441 u86 86),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2122,Z6829,Z2122,Z2122⟩,⟨(R u57 Z2949 57),(R (R Z7255 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z711,(R Z4344 u86 86),Z711,Z711⟩,⟨Z1470,Z6044,Z1470,Z1470⟩,⟨Z2329,Z6934,Z2329,Z2329⟩,⟨Z3200,Z7395,Z3200,Z3200⟩⟩,⟨⟨Z816,(R Z4773 u8 8),Z816,Z816⟩,⟨(R u91 Z1585 91),Z6340,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2462 108),(R (R Z7042 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3319,Z7529,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,Z7565,(R u65 Z31 65)⟩,⟨Z883,(R (R Z4804 u8 8) u86 86),Z883,Z883⟩,⟨Z1636,Z6500,Z1636,Z1636⟩,⟨Z2560,Z7072,Z2560,Z2560⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3665,Z7782,(R (R Z294 u69 69) u86 86)⟩,⟨Z1113,Z5121,Z1113,Z1113⟩,⟨(R u101 Z1889 101),(R (R Z6752 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2856 u117 117) u120 120),(R (R Z7186 u10 10) u74 74),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z596,(R Z4000 u8 8),Z596,Z596⟩,⟨(R Z1358 u74 74),(R Z5671 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2207,(R Z6862 u104 104),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7290 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z750,(R Z4568 u36 36),Z750,Z750⟩,⟨Z1509,Z6168,Z1509,Z1509⟩,⟨Z2376,(R Z6974 u104 104),Z2376,Z2376⟩,⟨Z3257,Z7439,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R Z7661 u104 104),(R u65 Z71 65)⟩,⟨(R Z931 u86 86),(R Z4857 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1656,Z6584,Z1656,Z1656⟩,⟨(R u52 Z2600 52),Z7108,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z346,Z3724,(R Z7815 u104 104),Z346⟩,⟨Z1184,(R Z5213 u86 86),Z1184,Z1184⟩,⟨(R u37 Z1960 37),Z6776,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z648,Z4136,Z648,Z648⟩,⟨(R u91 Z1388 91),(R Z5774 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2263 108),Z6892,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),Z7337,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,Z4676,Z771,Z771⟩,⟨Z1527,(R (R Z6210 u10 10) u74 74),Z1527,Z1527⟩,⟨Z2409,Z6998,Z2409,Z2409⟩,⟨Z3274,Z7474,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7720,(R u65 Z130 65)⟩,⟨Z989,(R Z4882 u8 8),Z989,Z989⟩,⟨Z1755,Z6668,Z1755,Z1755⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7134,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z400,Z3803,Z400,Z400⟩,⟨(R u56 Z1216 56),Z5372,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6800,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z7239 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z680,Z4252,Z680,Z680⟩,⟨(R u91 Z1422 91),Z5972,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R (R Z6912 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3184,Z7369,Z3184,Z3184⟩⟩,⟨⟨(R Z799 u8 8),(R Z4756 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1553,(R Z6262 u104 104),Z1553,Z1553⟩,⟨Z2435,Z7025,Z2435,Z2435⟩,⟨Z3300,Z7509,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z186,Z3614,(R Z7747 u104 104),Z186⟩,⟨(R Z1038 u116 116),Z5075,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1801,Z6732,Z1801,Z1801⟩,⟨(R (R (R Z2802 u86 86) u117 117) u120 120),Z7164,(R (R (R Z2802 u86 86) u117 117) u120 120),(R (R (R Z2802 u86 86) u117 117) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3873,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5472 u36 36) u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2144 108),Z6837,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2953 57),(R (R Z7260 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4432 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1481 85),Z6068,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2342,(R Z6938 u104 104),Z2342,Z2342⟩,⟨Z3204,Z7401,Z3204,Z3204⟩⟩,⟨⟨Z820,(R Z4783 u8 8),Z820,Z820⟩,⟨(R u91 Z1592 91),Z6358,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2468 108),(R (R Z7047 u10 10) u74 74),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3337,Z7534,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39165 ok39165)
