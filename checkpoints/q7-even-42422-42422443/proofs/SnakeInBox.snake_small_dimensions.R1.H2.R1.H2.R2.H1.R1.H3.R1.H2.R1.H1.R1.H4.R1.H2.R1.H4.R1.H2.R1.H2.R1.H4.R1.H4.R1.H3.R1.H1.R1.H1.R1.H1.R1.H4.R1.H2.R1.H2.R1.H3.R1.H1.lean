import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s38174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 15570370688) (lf 57349)) (node (lf 55528357437477) (lf 1080971125435793466) (lf 84665616908314) (lf 55528357437477)) (node (lf 12953575583) (lf 6862999535715749363752) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643239) (lf 1071955127135223822) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 3195211) (lf 846753699786473484) (lf 1155085)) (node (lf 33538124898341) (lf 1135039060579942512) (lf 130849266073632) (lf 33538124898341)) (node (lf 7449862223) (lf 9150395804158429397038) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 846766893926080548) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080579607) (lf 3408255) (lf 738668406630514702) (lf 2080579607)) (node (lf 1532083) (lf 8265105198911463276568) (lf 1062952873400696874) (lf 1532083)) (node (lf 696345) (lf 9298276011418640646208) (lf 696345) (lf 696345)) (node (lf 7852564533) (lf 999920075568562268) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186381) (lf 1134993976845107230) (lf 693635715065659412) (lf 103914386186381)) (node (lf 855787295844221082) (lf 8265105201110486532124) (lf 1062952874743267388) (lf 855787295844221082)) (node (lf 123710025195679) (lf 120955406614579) (lf 123710025195679) (lf 123710025195679)) (node (lf 1139548161054703804) (lf 1071941382837223450) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597575) (lf 3326245) (lf 8781289767206029213708) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1116999922857476160) (lf 891816090647625754) (lf 8412490009117514285188)) (node (lf 70922862534689) (lf 7822203208151649861676) (lf 70922862534689) (lf 70922862534689)) (node (lf 136905372803301) (lf 999880487445356564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593105863866925062) (lf 3211615) (lf 891816089708101644) (lf 9961593105863866925062)) (node (lf 103915460010125) (lf 8264843990133075312664) (lf 1062970465587003424) (lf 103915460010125)) (node (lf 1843405) (lf 8412724199592309817390) (lf 1843405) (lf 1843405)) (node (lf 131407411994799) (lf 122052099334186) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330428900450345598996) (lf 1008889888743620632) (lf 738668412804562958) (lf 10330428900450345598996)) (node (lf 9002839869819446395028) (lf 8855148809891132719132) (lf 1071986461069115434) (lf 9002839869819446395028)) (node (lf 8255135771) (lf 9298185957018279116896) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 738667313829806092) (lf 2040055) (lf 2040055))) (node (node (lf 18144022421519) (lf 1135014319756378152) (lf 990873288056324116) (lf 18144022421519)) (node (lf 68723839311925) (lf 6862945487022662680606) (lf 1044957174105358428) (lf 68723839311925)) (node (lf 1843297) (lf 135805659054190) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 108862658117668) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 693631311247785996) (lf 10000343173)) (node (lf 15503515783) (lf 1144030866671910996) (lf 990876589007536154) (lf 15503515783)) (node (lf 1035945575865442498) (lf 7822284272944942678060) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255266859) (lf 127553684004890) (lf 8255266859) (lf 8255266859))) (node (node (lf 14161191059) (lf 3309933) (lf 8781641047976964751372) (lf 14161191059)) (node (lf 61026049810447) (lf 8264916047727113371672) (lf 108862657396772) (lf 61026049810447)) (node (lf 6241820693) (lf 9298023803242437673012) (lf 6241820693) (lf 6241820693)) (node (lf 132507192107241) (lf 122052099334192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 8191201123528620867598) (lf 120407194837147)) (node (lf 2023615) (lf 8264916049926136627228) (lf 127558113525808) (lf 2023615)) (node (lf 12839492374438441861204) (lf 98415687041036) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 78074452770830) (lf 8523833403) (lf 8523833403))) (node (node (lf 855771350710796430) (lf 837765197531136046) (lf 8707709960891962720276) (lf 855771350710796430)) (node (lf 103916399599773) (lf 9371729702649489375262) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 1112511163147206668) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 103363220308016) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 999876089398689804) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 1117015862219309152) (lf 1062939679260966944) (lf 1044936279962468516)) (node (lf 1794255) (lf 9298122878036193493036) (lf 1794255) (lf 1794255)) (node (lf 13429788191944845590572) (lf 13289021472) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108257235091) (lf 3375481) (lf 891794099609436174) (lf 117108257235091)) (node (lf 62126769446959) (lf 7822257240352062128152) (lf 1044957170347261988) (lf 62126769446959)) (node (lf 1108007568553853078) (lf 8855392024062220468288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 1071960072789655603) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069837) (lf 1144000076588236828) (lf 999877191192526862) (lf 51129237069837)) (node (lf 12416622745) (lf 7822257242551085383708) (lf 1062958376327938108) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 98417297653796) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492541) (lf 990873291009523732) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625612834976808796184) (lf 1144021519413788718) (lf 8781713109969049321492) (lf 10625612834976808796184)) (node (lf 9298023808194401632412) (lf 9298239963929923944478) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 78068748517390) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293453) (lf 122059079352414) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3326235) (lf 5460875833932270125068) (lf 286727)) (node (lf 88255274378863047984037892) (lf 954868683447631936) (lf 999883785980166170) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 8486340035802906968104) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 78073916481550) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 127552744407052) (lf 9887652997285959254020)) (node (lf 59927477723179) (lf 1135043458626453624) (lf 127555965780000) (lf 59927477723179)) (node (lf 1827023) (lf 8486340039101441851438) (lf 1827023) (lf 1827023)) (node (lf 110621361578709332567834670) (lf 999889283538378788) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671562903) (lf 3309953) (lf 108861180870670) (lf 10671562903)) (node (lf 33538661720085) (lf 9150593950447406153752) (lf 15570878506) (lf 33538661720085)) (node (lf 8120967193) (lf 9150548947436481200212) (lf 8120967193) (lf 8120967193)) (node (lf 16712114389) (lf 1071977669606621276) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572181645) (lf 878296496611885096) (lf 846758097832902676) (lf 121506572181645)) (node (lf 1126004372998078618) (lf 9150593952646429409308) (lf 1062970471626932316) (lf 1126004372998078618)) (node (lf 123710025097375) (lf 122057804283998) (lf 123710025097375) (lf 123710025097375)) (node (lf 1139544861982818492) (lf 9127198752) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1335443) (lf 3457321) (lf 6051198665889813790732) (lf 1335443)) (node (lf 1368103) (lf 1144021520621748288) (lf 8707709964190497603610) (lf 1368103)) (node (lf 106115624304824) (lf 9150368781461153497132) (lf 106115624304824) (lf 106115624304824)) (node (lf 1117024664621465828) (lf 81372450807828) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 8707709956493916209164) (lf 7600842271574514024582)) (node (lf 103365704188044) (lf 6420178589958019465240) (lf 1071978764487606304) (lf 103365704188044)) (node (lf 12470404365078758055954) (lf 9150620984139798331438) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9372026984762366017742) (lf 135805524607018) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84122707067016) (lf 1080947482781679640) (lf 127552878624782) (lf 84122707067016)) (node (lf 417831) (lf 6346436651858344083484) (lf 990895278289027120) (lf 417831)) (node (lf 14832853147) (lf 9150666049822886068324) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 108861047504908) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 878304193461829676) (lf 1071938082556952596) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 7084324430306089467934) (lf 1071984269427851356) (lf 95507501207548606221221916)) (node (lf 8657838175) (lf 806222408020246540) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808625) (lf 1062939681140604964) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 8117261023746805940236) (lf 11074183301)) (node (lf 31339370061861) (lf 1080981567642140758) (lf 999883788262293530) (lf 31339370061861)) (node (lf 8486466157489704943750) (lf 9150449846254446313516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 1071941381091909658) (lf 16040943843) (lf 16040943843))) (node (node (lf 29139004497941) (lf 3244399) (lf 999876091680899084) (lf 29139004497941)) (node (lf 131404458745999) (lf 9371720692151699734552) (lf 1062939679261065252) (lf 131404458745999)) (node (lf 120960574963860) (lf 8265006138411358617658) (lf 120960574963860) (lf 120960574963860)) (node (lf 132507124990184) (lf 135805524607024) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 8043618172539944263818) (lf 954870333855924252) (lf 990900779202871310) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 9297933718055750565916) (lf 127558247759920) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 81372987678740) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 999877191729397774) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552427150) (lf 954870335063883822) (lf 1062958373643583508) (lf 999903581552427150)) (node (lf 106115557138589) (lf 8264979101420431556638) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 1071955127001006092) (lf 15504007331) (lf 15504007331)) (node (lf 116061638510497148122693696) (lf 15570370608) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 10268778629) (lf 3326269) (lf 76974404141068) (lf 10268778629)) (node (lf 32438747504683) (lf 1144037459983581280) (lf 120952453414944) (lf 32438747504683)) (node (lf 1925315) (lf 9298167914032467279916) (lf 1925315) (lf 1925315)) (node (lf 139104396091621) (lf 15569674272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516071190661) (lf 3473785) (lf 8707529813608332689422) (lf 99516071190661)) (node (lf 62126769446953) (lf 9150422813661565763608) (lf 1062939680603734052) (lf 62126769446953)) (node (lf 8120885333) (lf 8265105220901695832128) (lf 8120885333) (lf 8120885333)) (node (lf 2056371) (lf 120959567585372) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521685) (lf 878300893987373086) (lf 8781713106670514438158) (lf 51129505521685)) (node (lf 16711688377) (lf 9297996768450533867548) (lf 1044956072446230588) (lf 16711688377)) (node (lf 1826911) (lf 12013600810) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 1071938084302340116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756967207516225560) (lf 1008905281906409524) (lf 84665214173210) (lf 10625756967207516225560)) (node (lf 4362592315) (lf 7822194198753371848744) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 846775145766289422) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244303) (lf 13288669312) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 639588115719241740) (lf 1106053)) (node (lf 99517413499043) (lf 1008911878976176192) (lf 846761396367917082) (lf 99517413499043)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 738671706172063764) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758603405) (lf 3342681) (lf 846753699786522636) (lf 13758603405)) (node (lf 59926672416805) (lf 1144052856904466556) (lf 120959567364128) (lf 59926672416805)) (node (lf 16040714439) (lf 8265006131814288850990) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 3422945322) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 1062927584633028622) (lf 14429642899)) (node (lf 103916265447573) (lf 9372026936926361485336) (lf 127558113525802) (lf 103916265447573)) (node (lf 6376104027) (lf 8855473099850629562452) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 1071986461069115443) (lf 16980549813) (lf 16980549813))) (node (node (lf 990878240020267148) (lf 878307491728326696) (lf 1062930883167911956) (lf 990878240020267148)) (node (lf 68723839311931) (lf 9150666010240467468316) (lf 1062971571138560094) (lf 68723839311931)) (node (lf 140202699612319) (lf 15570722952) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 122054918258720) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3244331) (lf 8117234002149041668108) (lf 1089541)) (node (lf 11342766243) (lf 1026937276360065108) (lf 127556637638682) (lf 11342766243)) (node (lf 12953567416) (lf 7084360466799689891884) (lf 12953567416) (lf 12953567416)) (node (lf 1117024664621465768) (lf 84665818234906) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9530605704) (lf 3408231) (lf 999907978323410956) (lf 9530605704)) (node (lf 1062952877763625100) (lf 8264852997332330070040) (lf 1071986461069115424) (lf 1062952877763625100)) (node (lf 14430134419) (lf 9298276001523035996206) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 12013535274) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 1134990678310223896) (lf 108861181001742) (lf 1269787)) (node (lf 1515687) (lf 8264898035527627112476) (lf 1071960072789655600) (lf 1515687)) (node (lf 14698569883) (lf 9372063014101892137072) (lf 14698569883) (lf 14698569883)) (node (lf 1121531563521933496) (lf 1062926487001071628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572064459407374) (lf 1008913530458210348) (lf 990873288056373268) (lf 86441664369572064459407374)) (node (lf 95509714816837451367415836) (lf 8412490003615593103390) (lf 1062977070307311710) (lf 95509714816837451367415836)) (node (lf 6510321697) (lf 135799081533452) (lf 6510321697) (lf 6510321697)) (node (lf 70927023743041) (lf 103363220308010) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 8781343810401557757964) (lf 10134560903)) (node (lf 92919941079177) (lf 1135024763170685014) (lf 8781713113267584204826) (lf 92919941079177)) (node (lf 876635) (lf 8265096202707324796972) (lf 876635) (lf 876635)) (node (lf 68727060930667) (lf 3422896160) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83417800140907063963435012) (lf 3457393) (lf 8781713105571002810380) (lf 83417800140907063963435012)) (node (lf 130854635823246) (lf 8264925054926368129048) (lf 1044938478649311268) (lf 130854635823246)) (node (lf 134155184283796) (lf 9150449853951027707962) (lf 134155184283796) (lf 134155184283796)) (node (lf 111830139851395718072385586) (lf 8590352432) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 1008913529384468508) (lf 1071965572495687694) (lf 18143888236565)) (node (lf 3825639449) (lf 7822203199355556839452) (lf 129757942218800) (lf 3825639449)) (node (lf 139103053766813) (lf 98416626565146) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 78074453426190) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528793629) (lf 1035935128356700206) (lf 8707854076080038838292) (lf 53328528793629)) (node (lf 139101174472861) (lf 8855301933377975222302) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693667) (lf 693632411363393550) (lf 7315693667) (lf 7315693667)) (node (lf 3326211) (lf 108864268730428) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138699) (lf 3547567) (lf 891802895568371724) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 1117018065000661092) (lf 130849266024480) (lf 90068884532267570048622602)) (node (lf 8634058124478226382986) (lf 9150620983040286703660) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590573) (lf 130849266098208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 3375485) (lf 693632410759413774) (lf 117110136348821)) (node (lf 11216124835161333678124) (lf 8855301930079440338968) (lf 122052099309610) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 8855446067257749012544) (lf 6510272537) (lf 6510272537)) (node (lf 9224480056518695862450) (lf 129755661099116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537050976269) (lf 963857191004717086) (lf 693635709294297108) (lf 33537050976269)) (node (lf 1531963) (lf 8412580074508629049372) (lf 1044957171957874748) (lf 1531963)) (node (lf 69825364418591) (lf 16577003568) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180253) (lf 84671522488346) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2886000675) (lf 1116999922052169780) (lf 990876586591125530) (lf 2886000675)) (node (lf 4228341807) (lf 9371720700947792756776) (lf 4228341807) (lf 4228341807)) (node (lf 1099005867797004452) (lf 990890333842407438) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178773) (lf 1071977666720940124) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 8117206980551277395980) (lf 1597573)) (node (lf 99517413499013) (lf 1035935129564659776) (lf 127553683980314) (lf 99517413499013)) (node (lf 35738221944865) (lf 9298113868637915480104) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608659625) (lf 81367283400724) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 25840603750407) (lf 3277149) (lf 127552744456204) (lf 25840603750407)) (node (lf 33538124849165) (lf 6641530511643681980440) (lf 130855172161568) (lf 33538124849165)) (node (lf 16040714383) (lf 9298023799943902789678) (lf 16040714383) (lf 16040714383)) (node (lf 132507192058031) (lf 13289021482) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7895918115861830975622) (lf 864774700667502616) (lf 891802895702589454) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 7084261378811794538524) (lf 1071978764487606314) (lf 134702859460757)) (node (lf 6376087635) (lf 9372081013107238862932) (lf 6376087635) (lf 6376087635)) (node (lf 991351) (lf 639588122027474956) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 1026927928699289640) (lf 8707601874500905631764) (lf 1302559)) (node (lf 68723570860077) (lf 9372062967922403770396) (lf 15570878592) (lf 68723570860077)) (node (lf 9371954918371161194654) (lf 129754385678444) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678942) (lf 9127854112) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 8781316788803793485836) (lf 2483200005)) (node (lf 11745419427) (lf 1117009265149542484) (lf 8191345245313766752282) (lf 11745419427)) (node (lf 1859779) (lf 8412553061706957799468) (lf 1859779) (lf 1859779)) (node (lf 7315742763) (lf 108861986332698) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 3178861) (lf 108861047439372) (lf 5570207763)) (node (lf 26941189316623) (lf 6420241640352802766872) (lf 990882084149346340) (lf 26941189316623)) (node (lf 761941) (lf 9297996781644673400884) (lf 761941) (lf 761941)) (node (lf 62129856946225) (lf 13287972912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85232590957989897477251082) (lf 711654512359882780) (lf 1062927584633159694) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 6641602571436743295004) (lf 15570878512) (lf 1466535)) (node (lf 68725987057749) (lf 135802302988339) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 693632417067646990) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 1116999921515298860) (lf 1071938082557001748) (lf 122606218076303)) (node (lf 106115557187741) (lf 8264925058224903012382) (lf 129757942382700) (lf 106115557187741)) (node (lf 15101313244) (lf 135799081615372) (lf 15101313244) (lf 15101313244)) (node (lf 70926889590849) (lf 15570370602) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 76969035431948) (lf 11208351879)) (node (lf 128105521160357) (lf 1026943873429831776) (lf 90163174998048) (lf 128105521160357)) (node (lf 1794253) (lf 9298113870836938735660) (lf 1794253) (lf 1794253)) (node (lf 68726792429613) (lf 12012879904) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371454885892) (lf 3424627) (lf 666610812324053006) (lf 83418980840616371454885892)) (node (lf 35737416622125) (lf 7822230218754297856024) (lf 1071965573972082724) (lf 35737416622125)) (node (lf 122609976533143) (lf 9150548933142830039098) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 108864268107827) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 1116978478823964700) (lf 990869991937769486) (lf 15944730714125)) (node (lf 8120705081) (lf 9150368772665060474908) (lf 129750962896944) (lf 8120705081)) (node (lf 139103322218653) (lf 12013600800) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607277) (lf 81372987605012) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 35736342732825) (lf 1116999921649516590) (lf 999880489727410196) (lf 35736342732825)) (node (lf 139100905906333) (lf 8855401012569777553438) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564517) (lf 738668407637180430) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1062952875280138300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 352267) (lf 3260741) (lf 8707601870102859120652) (lf 352267)) (node (lf 26941055131685) (lf 1135033563021803622) (lf 120952453464096) (lf 26941055131685)) (node (lf 15906611405) (lf 9372080991117006307372) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 90163376373796) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230218758660702340) (lf 3473789) (lf 1044919785474965518) (lf 7822230218758660702340)) (node (lf 483379) (lf 8855392002071987912728) (lf 8590327850) (lf 483379)) (node (lf 794709) (lf 9371981922920320254016) (lf 794709) (lf 794709)) (node (lf 8121131061) (lf 13288603699) (lf 8121131061) (lf 8121131061))) (node (node (lf 85837127663781805736280084) (lf 1080950781316562974) (lf 8191048004439824875540) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 9371810766343270563868) (lf 1062977068025610300) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 13288669235) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 990876589544407066) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15235080355) (lf 954870335869190202) (lf 738675004505620506) (lf 15235080355)) (node (lf 8523341871) (lf 7822203205952626606120) (lf 8523341871) (lf 8523341871)) (node (lf 13208400242012121219110) (lf 127555362471950) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293461) (lf 1071978766232567902) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 1071986462813962348) (lf 155653)) (node (lf 55528894308389) (lf 1116999922454822970) (lf 846761396367867930) (lf 55528894308389)) (node (lf 17114341567) (lf 7084360464600666636328) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 1112519959374577678) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1206980094170578948) (lf 3244363) (lf 108861046734860) (lf 1206980094170578948)) (node (lf 24741897609229) (lf 1144046256076603504) (lf 8590327840) (lf 24741897609229)) (node (lf 6375989263) (lf 9297969756748374245422) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 108862657421348) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838675991) (lf 3441023) (lf 78068144406542) (lf 5838675991)) (node (lf 1466531) (lf 8855401009271242670104) (lf 103362683437098) (lf 1466531)) (node (lf 8120868889) (lf 9372062987713613070400) (lf 8120868889) (lf 8120868889)) (node (lf 7852433461) (lf 127558113525811) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230797) (lf 1135014319085289502) (lf 738671705165398036) (lf 121506572230797)) (node (lf 1126004373065261234) (lf 9371909845535072895004) (lf 1071960073998024764) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 120958292656220) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054572732) (lf 84671523192858) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1204363) (lf 3375401) (lf 639588121490604044) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1135012668542779456) (lf 8117414153830718210074) (lf 8412526037914533249156)) (node (lf 70922862469153) (lf 8264925065921484406828) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789388457) (lf 127553281351700) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105864873598986) (lf 3277151) (lf 8117414146134136815628) (lf 9961593105864873598986)) (node (lf 130304812884133) (lf 9371648634557661675544) (lf 1071977664975962144) (lf 130304812884133)) (node (lf 1974477) (lf 9150593962542034059310) (lf 1974477) (lf 1974477)) (node (lf 140203773485231) (lf 15569674282) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 78068547141646) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 9150296715071022415900) (lf 129750962896938) (lf 9002857884217955877012)) (node (lf 14967087323) (lf 9150666047623862812768) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 76974941093900) (lf 2089207) (lf 2089207))) (node (node (lf 34636831121423) (lf 1144021519011135528) (lf 999880487445282836) (lf 34636831121423)) (node (lf 68723839311917) (lf 7084306415907579953182) (lf 8707863122861712195676) (lf 68723839311917)) (node (lf 6510338141) (lf 9127854131) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841393) (lf 990882087102545956) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 693631311650439180) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1008923973604081750) (lf 1044957169676173338) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 7896071249239915102252) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 1062934181702950938) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403111059) (lf 3342701) (lf 990868892426141708) (lf 10403111059)) (node (lf 61027123585039) (lf 8855211858086892765208) (lf 990882084149395492) (lf 61027123585039)) (node (lf 121510330785941) (lf 9371810779537410097204) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175194349) (lf 15569674288) (lf 16175194349) (lf 16175194349))) (node (node (lf 102814874558611) (lf 864776899690758172) (lf 1044938477172916238) (lf 102814874558611)) (node (lf 1368215) (lf 8412490002516081475612) (lf 1062970465587003440) (lf 1368215)) (node (lf 12839366271999406669852) (lf 135799082385420) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 846754804398522382) (lf 17114833147) (lf 17114833147))) (node (node (lf 999886538786652302) (lf 864786795295408174) (lf 8781496937186935144468) (lf 999886538786652302)) (node (lf 139100906021037) (lf 6862999530218191224862) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 127555362455564) (lf 15772459235) (lf 15772459235)) (node (lf 70926621089857) (lf 13288669232) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10268778631) (lf 3178813) (lf 127552744325132) (lf 10268778631)) (node (lf 1044928033423917192) (lf 1117015865977405536) (lf 1071946878649925664) (lf 1044928033423917192)) (node (lf 1925327) (lf 9371909854331165917228) (lf 1925327) (lf 1925327)) (node (lf 139104396091627) (lf 13288529952) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321931657349) (lf 3408249) (lf 8117234003248553295886) (lf 86321931657349)) (node (lf 35737416605737) (lf 7896044216647034552344) (lf 1062977066414997540) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 9150539929242110165056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 1071960077420576828) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569883) (lf 756691608145297438) (lf 1062977064938602510) (lf 51131384569883)) (node (lf 16711622837) (lf 8264979100320919928860) (lf 1071965575582695484) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 90169081258020) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889361469) (lf 999880490264281108) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756950164884652056) (lf 878304193998700596) (lf 1062930884510711828) (lf 10625756950164884652056)) (node (lf 9298010295745849426076) (lf 9372080983420424912926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081112293) (lf 98415820537870) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326221) (lf 15570878600) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 5682236762817187397644) (lf 155659)) (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 1062934181702877210) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9297996775047603634216) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 135799216537614) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537246853) (lf 3227987) (lf 1062926485121482764) (lf 10537246853)) (node (lf 59926403964941) (lf 1144050654123114616) (lf 1062952873400696864) (lf 59926403964941)) (node (lf 1958095) (lf 9150422825756193669166) (lf 1958095) (lf 1958095)) (node (lf 110620845065368920025317422) (lf 1062947929356861476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893319) (lf 702645114081869848) (lf 990869989521358862) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 8855464059666025971736) (lf 129755660517418) (lf 93091568025198314593337380)) (node (lf 991257) (lf 8412724220483030745172) (lf 991257) (lf 991257)) (node (lf 16712114357) (lf 1112519964609069148) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730837) (lf 783718703467708456) (lf 990873288056242196) (lf 121508719730837)) (node (lf 1548349) (lf 9298167905236374257692) (lf 1071977670881689692) (lf 1548349)) (node (lf 140202833862815) (lf 122054918463582) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 103363220308000) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3522857) (lf 666609713886167052) (lf 1597587)) (node (lf 3154452519) (lf 963886881576763476) (lf 8781496940485470027802) (lf 3154452519)) (node (lf 106115624304824) (lf 9297942734051098345516) (lf 106115624304824) (lf 106115624304824)) (node (lf 9150666052579048063144) (lf 98416223846420) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171597) (lf 3228003) (lf 8781496932788888633356) (lf 1171597)) (node (lf 129754989961380) (lf 6862900447727854010392) (lf 129757942218784) (lf 129754989961380)) (node (lf 14430150867) (lf 9298194936729743179822) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 130849266098218) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101165338640532) (lf 1080971123154092056) (lf 1062927584633110542) (lf 101165338640532)) (node (lf 93696104730989123072213014) (lf 6420223628153316507676) (lf 999902477677985840) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 9372081021903331885156) (lf 14967070931) (lf 14967070931)) (node (lf 8658034805) (lf 990868892963012620) (lf 8658034805) (lf 8658034805))) (node (node (lf 52228882882575) (lf 864785695783780396) (lf 81372450734100) (lf 52228882882575)) (node (lf 95509714830349899919687724) (lf 7822194193255813709854) (lf 127558113820764) (lf 95509714830349899919687724)) (node (lf 6510338081) (lf 1112467182681440268) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808609) (lf 1071946880395362340) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3522869) (lf 8191048000041778364428) (lf 1105927)) (node (lf 10920724719606218145828) (lf 1080981571400237142) (lf 1062977065743908890) (lf 10920724719606218145828)) (node (lf 745551) (lf 9298023798844391161900) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 84670985691162) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190542357) (lf 3285391) (lf 1062977064804384780) (lf 46731190542357)) (node (lf 104465350049934) (lf 6862972505321892069400) (lf 1071946878650023972) (lf 104465350049934)) (node (lf 1098999269653364884) (lf 8412580091001303466042) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 958515) (lf 130849266098224) (lf 958515) (lf 958515))) (node (node (lf 8043618171440365453450) (lf 963856091493089308) (lf 999907978457628686) (lf 8043618171440365453450)) (node (lf 1515577) (lf 9371720694350722990108) (lf 1062971565098647600) (lf 1515577)) (node (lf 123709890978005) (lf 98416223911956) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 127552879394830) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 1008901983371526190) (lf 1071965572898340884) (lf 8191210140077751713934)) (node (lf 139101174472885) (lf 8486340030305348829214) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772442787) (lf 1112519959240359948) (lf 15772442787) (lf 15772442787)) (node (lf 3162371) (lf 129751499767856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11342520453) (lf 3350935) (lf 738667307521572876) (lf 11342520453)) (node (lf 58827026571307) (lf 1144037463741677664) (lf 122052099260448) (lf 58827026571307)) (node (lf 1925339) (lf 9371954890327439704108) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 15570722848) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 3539321) (lf 8781316789903305113614) (lf 117108257235077)) (node (lf 11215908654132681343016) (lf 9297996766251510611992) (lf 103358119936042) (lf 11215908654132681343016)) (node (lf 5839167513) (lf 9150548936441364922432) (lf 5839167513) (lf 5839167513)) (node (lf 1859795) (lf 122059079008307) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477261) (lf 837756401438113822) (lf 1062927585975828494) (lf 33537319477261)) (node (lf 12416524441) (lf 7822284264148849655836) (lf 8707854098070271393852) (lf 12416524441)) (node (lf 69825498701911) (lf 9127223344) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419772) (lf 81372988309524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516209176) (lf 1008913530995081268) (lf 84665616826394) (lf 10625756967207516209176)) (node (lf 4362592303) (lf 8264916056523206393896) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 108861181026318) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260687) (lf 999920072682881116) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 639588116121894924) (lf 1138821)) (node (lf 125906229436579) (lf 1008913531800387648) (lf 108861986308122) (lf 125906229436579)) (node (lf 35738356162593) (lf 9298023796645367906344) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 738671710735466516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758734477) (lf 3178845) (lf 108861046784012) (lf 13758734477)) (node (lf 33538393350157) (lf 5829873772398985314328) (lf 122059079008288) (lf 33538393350157)) (node (lf 13893165199) (lf 8412580084404233699374) (lf 13893165199) (lf 13893165199)) (node (lf 132507192090855) (lf 12012879914) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671546503) (lf 783709907374686232) (lf 1071934784021987342) (lf 10671546503)) (node (lf 101716973625493) (lf 6346391615862070296604) (lf 1062970465587003434) (lf 101716973625493)) (node (lf 6241869907) (lf 9150666041026793046100) (lf 6241869907) (lf 6241869907)) (node (lf 16443547861) (lf 1071986465699643500) (lf 16443547861) (lf 16443547861))) (node (node (lf 990895282651873428) (lf 954870334661230632) (lf 1071938082556870676) (lf 990895282651873428)) (node (lf 33539064504365) (lf 9298239962830412316700) (lf 1071978770393317470) (lf 33539064504365)) (node (lf 140202699579551) (lf 15570370679) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457101795695841518534718) (lf 15570370592) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 8191020978444014092300) (lf 1409392645)) (node (lf 11745435815) (lf 1035944475614822484) (lf 1062958374046236698) (lf 11745435815)) (node (lf 12953551032) (lf 9297969755648862617644) (lf 12953551032) (lf 12953551032)) (node (lf 1117024664621449384) (lf 98416625795098) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1204243) (lf 3424615) (lf 127556637523980) (lf 1204243)) (node (lf 1433647) (lf 8855148807692109463576) (lf 129750962896928) (lf 1433647)) (node (lf 8043744303020015894674) (lf 7084387492795500675124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 103358119960624) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673631771) (lf 1135014318682636312) (lf 990869989521489934) (lf 32437673631771)) (node (lf 1515671) (lf 8855193845887406506012) (lf 103362683437104) (lf 1515671)) (node (lf 16846119067) (lf 9372081028500401651824) (lf 16846119067) (lf 16846119067)) (node (lf 136905708437688) (lf 1071933686255829004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 87421577519247) (lf 1026927928967725100) (lf 999880487445331988) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 9371720695450234617886) (lf 8781713150650979549278) (lf 95509714830349899516968988)) (node (lf 70925010313249) (lf 806234502648332300) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 13288669226) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 693631317019148300) (lf 11208302727)) (node (lf 128104447402149) (lf 1135024766928781398) (lf 1062934183045595162) (lf 128104447402149)) (node (lf 1486246157188972554) (lf 8412670155297269645356) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 59930565189677) (lf 12012830752) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 1062926486464200716) (lf 83418980732527781374738436)) (node (lf 1071961176664227982) (lf 8855220865286147522584) (lf 8707709969688055742500) (lf 1071961176664227982)) (node (lf 1761367) (lf 9298023806540972556346) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 12013535280) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 1026927927893983260) (lf 108861181657102) (lf 18143888236557)) (node (lf 8120639541) (lf 8264925057125391384604) (lf 130857453862960) (lf 8120639541)) (node (lf 139103322218709) (lf 84671523119130) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 693635715602530324) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749209) (lf 1080959577409585198) (lf 8781641052375011262484) (lf 35736342749209)) (node (lf 103915996946589) (lf 9150449838557864919070) (lf 103915996946589) (lf 103915996946589)) (node (lf 6778806309) (lf 806229005224329230) (lf 6778806309) (lf 6778806309)) (node (lf 3514795) (lf 990895281242079292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 3178821) (lf 8117306059743079727116) (lf 106507)) (node (lf 90068884532266470469812234) (lf 1135032463510175844) (lf 8590278688) (lf 90068884532266470469812234)) (node (lf 1810637) (lf 9150666019036560490540) (lf 1810637) (lf 1810637)) (node (lf 9298240007368016167116) (lf 130853897093152) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6641530511650192507012) (lf 3391869) (lf 693632411162066958) (lf 6641530511650192507012)) (node (lf 11216124835161333661736) (lf 9298023787849274884120) (lf 15569649706) (lf 11216124835161333661736)) (node (lf 991319) (lf 9150593972437638709312) (lf 991319) (lf 991319)) (node (lf 2007157) (lf 130855172161587) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 1008893187278503966) (lf 693635709696950292) (lf 51129237020685)) (node (lf 33539064422427) (lf 8855301932278463594524) (lf 8707863105269526151228) (lf 33539064422427)) (node (lf 105785658228184424664186958) (lf 103363220308019) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180221) (lf 84671522537498) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6644129827) (lf 1135014320561684532) (lf 127553683849242) (lf 6644129827)) (node (lf 4228341791) (lf 6641611585233067819048) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260004) (lf 999877188910473230) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195157) (lf 120955406909532) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3326241) (lf 8190993956846249820172) (lf 1138823)) (node (lf 125906229436549) (lf 1080969473014235200) (lf 1062934181702926362) (lf 125906229436549)) (node (lf 70922862567473) (lf 9298167911833444024360) (lf 70922862567473) (lf 70922862567473)) (node (lf 136905372803303) (lf 846758097833058324) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43433863667727) (lf 3293533) (lf 1062926485121531916) (lf 43433863667727)) (node (lf 59927477723173) (lf 6862891440528599253016) (lf 13288603680) (lf 59927477723173)) (node (lf 16175079631) (lf 8265096203806836424750) (lf 16175079631) (lf 16175079631)) (node (lf 140203907735759) (lf 120952453488682) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 878307490654584856) (lf 8191093037137563779086) (lf 1253401)) (node (lf 134702322458773) (lf 7822131141761518780444) (lf 129757942218794) (lf 134702322458773)) (node (lf 8255168603) (lf 9150593984532266614870) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 666609719791747084) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454295) (lf 1080956278874701864) (lf 81367082024980) (lf 18144022454295)) (node (lf 68723570860061) (lf 9372080982320913285148) (lf 1071986466974711916) (lf 68723570860061)) (node (lf 9371954918371161129118) (lf 129751499858028) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443678910) (lf 90169080627236) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 172037) (lf 3211569) (lf 666609719254876172) (lf 172037)) (node (lf 15503515811) (lf 1117009268907638868) (lf 1044956070164529178) (lf 15503515811)) (node (lf 827477) (lf 9150422824656682041388) (lf 827477) (lf 827477)) (node (lf 8255299691) (lf 990876586591281178) (lf 8255299691) (lf 8255299691))) (node (node (lf 5570256915) (lf 3195245) (lf 8191345237617185357836) (lf 5570256915)) (node (lf 61026184060967) (lf 6641602569237720039448) (lf 127554355019812) (lf 61026184060967)) (node (lf 6241820693) (lf 7822284277342989189172) (lf 6241820693) (lf 6241820693)) (node (lf 70926084202545) (lf 13289021488) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 85232590957988797898440714) (lf 756690508633669660) (lf 1071934784022118414) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 6862963500321660567580) (lf 129755660517424) (lf 1466519)) (node (lf 53332555767837) (lf 16577511475) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 78074452639758) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 1135001673426501676) (lf 81372450783252) (lf 122608365592731)) (node (lf 139101174472891) (lf 8412499010814847860766) (lf 1071986462277091436) (lf 139101174472891)) (node (lf 6913040483) (lf 98415686320140) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525345) (lf 129751499767850) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 846753699786391564) (lf 13355835527)) (node (lf 128104447385737) (lf 1035951068926492768) (lf 990882084149297184) (lf 128104447385737)) (node (lf 1925325) (lf 9371900847131911159852) (lf 1925325) (lf 1925325)) (node (lf 13429788193594314408036) (lf 16576282656) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83418980840616371656237060) (lf 3473779) (lf 6051198666989325418510) (lf 83418980840616371656237060)) (node (lf 62125695688749) (lf 8264952076524132401176) (lf 108862658052132) (lf 62125695688749)) (node (lf 1108007568553951430) (lf 9150593969139103825978) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 990895278289027123) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025429) (lf 1116999920441557020) (lf 1044957168870866958) (lf 33537051025429)) (node (lf 8120639529) (lf 6862999529118679597084) (lf 130850474541104) (lf 8120639529)) (node (lf 139103053717661) (lf 9127780384) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 81372987654164) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53328528777241) (lf 1135002772938129454) (lf 1062977065341255700) (lf 53328528777241)) (node (lf 7084401006900703232156) (lf 9371954882630858309662) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382426148) (lf 806234502782550030) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195149) (lf 1071960074534895676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155211) (lf 3293509) (lf 8781388846397831544844) (lf 1155211)) (node (lf 33538393350187) (lf 1117024658312331376) (lf 122052099309600) (lf 33538393350187)) (node (lf 14832738445) (lf 6862999539014284247086) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 98417296883748) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 8707556835206096961550) (lf 7822230220957683957892)) (node (lf 417827) (lf 9150539907251877609496) (lf 108864268107818) (lf 417827)) (node (lf 8120967253) (lf 9150666030031676768320) (lf 8120967253) (lf 8120967253)) (node (lf 8389566565) (lf 13289021568) (lf 8389566565) (lf 8389566565))) (node (node (lf 86322065875085) (lf 1080971123556745246) (lf 1044919785877618708) (lf 86322065875085)) (node (lf 105016045559963) (lf 8265096193911231774748) (lf 1071984267280367676) (lf 105016045559963)) (node (lf 105785658228184424395685918) (lf 13289021576) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664395965) (lf 999883788799164442) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1017911383462019235) (lf 1008908580441292858) (lf 8117306067439661121562) (lf 1017911383462019235)) (node (lf 8523341855) (lf 8264925063722461151272) (lf 8523341855) (lf 8523341855)) (node (lf 1612353544697692198) (lf 1062947927880466446) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3326229) (lf 122054918537310) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 129751499931756) (lf 286725)) (node (lf 55528894341157) (lf 1135009370007896122) (lf 108861986258970) (lf 55528894341157)) (node (lf 12819325103) (lf 9297969753449839362088) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 78073915924494) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1206988890263601156) (lf 3260747) (lf 990868890009813004) (lf 1206988890263601156)) (node (lf 59926403964965) (lf 1144046259834699888) (lf 990895278289027104) (lf 59926403964965)) (node (lf 7449731087) (lf 7084387489496965791790) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 108863664980004) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 3506559) (lf 78068547059726) (lf 5838725143)) (node (lf 1466515) (lf 9150548914451132366872) (lf 120959567364138) (lf 1466515)) (node (lf 991329) (lf 9372081002112122585152) (lf 991329) (lf 991329)) (node (lf 16980582645) (lf 135805257089116) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 1144001176099864606) (lf 81366679289876) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 8412724189696705167388) (lf 999920076843630684) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 120955406835804) (lf 123710025162911) (lf 123710025162911)) (node (lf 1139548160517701820) (lf 90169080578080) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335435) (lf 3408169) (lf 5682263784414951669772) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8191201130125690634266) (lf 8412526040113556504708)) (node (lf 96716463925156082222497824) (lf 8412499018511429255212) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136904835899561) (lf 1062930883168067604) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222791) (lf 3318163) (lf 8191201122429109239820) (lf 11745222791)) (node (lf 130303739076749) (lf 6198817661073102192664) (lf 127558247759904) (lf 130303739076749)) (node (lf 1974497) (lf 9298167915131978907694) (lf 1974497) (lf 1974497)) (node (lf 140203773452463) (lf 15570722858) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 1026927927625547800) (lf 108861180952590) (lf 101715094446217)) (node (lf 466995) (lf 9297870667660967264284) (lf 130850474541098) (lf 466995)) (node (lf 14832853203) (lf 9298240000213807661152) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 76974941143052) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165839) (lf 783720902490964012) (lf 127553281277972) (lf 52229017165839)) (node (lf 68723839311901) (lf 8855193846986918133790) (lf 8781650099156684619868) (lf 68723839311901)) (node (lf 70925010329693) (lf 12013600896) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 999889286357303332) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 6936669403027247153164) (lf 10000375941)) (node (lf 1384489) (lf 1008923977362178134) (lf 8707863086577828479002) (lf 1384489)) (node (lf 1035941177349128326) (lf 8265006130714777223212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726115) (lf 1062947928685772826) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161240211) (lf 3162479) (lf 1044957168736649228) (lf 14161240211)) (node (lf 91277957943850287122137102) (lf 9150359763266782461976) (lf 999889283538354212) (lf 91277957943850287122137102)) (node (lf 134705007206549) (lf 8855392017465150701620) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194345) (lf 15570722864) (lf 16175194345) (lf 16175194345))) (node (node (lf 6862900449933387776138) (lf 878307490923020316) (lf 8707709957593427836942) (lf 6862900449933387776138)) (node (lf 2023591) (lf 8855211860285916020764) (lf 1071977664975962160) (lf 2023591)) (node (lf 12839492374438441861148) (lf 78074452795406) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 108861181722638) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459926) (lf 878307492130979886) (lf 990900779605524500) (lf 999903581552459926)) (node (lf 139100906021021) (lf 7084360459103108497438) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789603) (lf 1062947927746248716) (lf 15369789603) (lf 15369789603)) (node (lf 70926620958785) (lf 120955406614576) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11342520455) (lf 3277117) (lf 1062926485121400844) (lf 11342520455)) (node (lf 1044936279962468488) (lf 1135030260728823904) (lf 3221569568) (lf 1044936279962468488)) (node (lf 1695883) (lf 8412724198492798189612) (lf 1695883) (lf 1695883)) (node (lf 132507057873069) (lf 120952453488672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 3424633) (lf 8191020979543525720078) (lf 99516339658901)) (node (lf 62125695672361) (lf 8264979098121896673304) (lf 1071984265669754916) (lf 62125695672361)) (node (lf 6510272597) (lf 9298113881832055013440) (lf 6510272597) (lf 6510272597)) (node (lf 2056419) (lf 120959567364147) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 774706006654812190) (lf 1071984264193359886) (lf 18143888187405)) (node (lf 12953526441) (lf 8486340029205837201436) (lf 108864268664892) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 135800692998180) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727329366109) (lf 127553282048020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87046201075363972919820312) (lf 878307492533633076) (lf 1071938083765469204) (lf 87046201075363972919820312)) (node (lf 9298023808193998979228) (lf 6862963506918730334248) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132901) (lf 135799215882254) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 129755660746860) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3359007) (lf 639588115048153100) (lf 286739)) (node (lf 95119098552483) (lf 963875882702389312) (lf 1071941381091835930) (lf 95119098552483)) (node (lf 17114325167) (lf 7822284270745919422504) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 693635709898276884) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11610988677) (lf 3227993) (lf 1071933684510441484) (lf 11610988677)) (node (lf 33538393350181) (lf 1144050657881211000) (lf 1071960072789655584) (lf 33538393350181)) (node (lf 1695887) (lf 9297996778346138517550) (lf 1695887) (lf 1695887)) (node (lf 110621361578709332567638062) (lf 1071955128611618852) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 999877188910317582) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 9150666008041444212760) (lf 130855172161578) (lf 93091568025198314593337364)) (node (lf 12691900407449786155032) (lf 9150593983432754987092) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980549861) (lf 1062971569863491678) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730829) (lf 878300894658461736) (lf 999880487445200916) (lf 121508719730829)) (node (lf 35738222026805) (lf 9371954881531346681884) (lf 120959567659100) (lf 35738222026805)) (node (lf 140202699612375) (lf 135804585312350) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 13288669216) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3162411) (lf 6936642381429482881036) (lf 1597603)) (node (lf 6912548903) (lf 1008922874092453972) (lf 990900780008177690) (lf 6912548903)) (node (lf 106115624304824) (lf 9371729710346070769708) (lf 106115624304824) (lf 106115624304824)) (node (lf 1080992019110461608) (lf 84665818152986) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171593) (lf 3457381) (lf 846753704350023692) (lf 1171593)) (node (lf 129753983254668) (lf 7084261376612771282968) (lf 130857453862944) (lf 129753983254668)) (node (lf 14698586323) (lf 9150666020136072118318) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 130853897093162) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101165338640520) (lf 1116976279800709144) (lf 78073915850766) (lf 101165338640520)) (node (lf 1515699) (lf 7084306414808068325404) (lf 127555965780016) (lf 1515699)) (node (lf 16846151899) (lf 9150666050922397696102) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515448) (lf 999876092217769996) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664369572614550798358) (lf 878307491996762156) (lf 846758097833033748) (lf 86441664369572614550798358)) (node (lf 95509714830349899919687708) (lf 7895981169550786134046) (lf 8781713149551467921500) (lf 95509714830349899919687708)) (node (lf 70925010329633) (lf 806229005090111500) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808577) (lf 90169081331748) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1044919785340747788) (lf 1543626759)) (node (lf 1333096278779019300) (lf 1117010364661170262) (lf 1071984264998666266) (lf 1333096278779019300)) (node (lf 876623) (lf 9371810775139363586092) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 90163376324640) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801155093) (lf 3309935) (lf 1071984264059142156) (lf 46732801155093)) (node (lf 130854635823270) (lf 7084333434206809341976) (lf 90168543805476) (lf 130854635823270)) (node (lf 134154714497172) (lf 8486367067296275890234) (lf 134154714497172) (lf 134154714497172)) (node (lf 1007715) (lf 130853897093168) (lf 1007715) (lf 1007715))) (node (node (lf 8043618172539877081226) (lf 963877533110681628) (lf 127556637540366) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 6862972507520915324956) (lf 1071978764487606320) (lf 4362543157)) (node (lf 139103322218715) (lf 81372988235796) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 1062927586512699406) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022470681) (lf 1008913530592428078) (lf 108861584310292) (lf 18144022470681)) (node (lf 106115557073053) (lf 9150422816960100646942) (lf 106115557073053) (lf 106115557073053)) (node (lf 8634112179769926238370) (lf 98415686975500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227907) (lf 130851011412016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11342651529) (lf 3375425) (lf 738667307924226060) (lf 11342651529)) (node (lf 90067113590792198824411146) (lf 1035953271707844708) (lf 15569600544) (lf 90067113590792198824411146)) (node (lf 1794187) (lf 9150611975841031946284) (lf 1794187) (lf 1794187)) (node (lf 139104396091597) (lf 129754385448992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 3187075) (lf 666610818766503950) (lf 117110136316053)) (node (lf 91882494649641645491191848) (lf 7822284261949826400280) (lf 13287948330) (lf 91882494649641645491191848)) (node (lf 794711) (lf 9371909865326282195008) (lf 794711) (lf 794711)) (node (lf 1859763) (lf 15570878515) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521677) (lf 864777999202385950) (lf 1071934785230585870) (lf 51129505521677)) (node (lf 16711622825) (lf 7896071240443822080028) (lf 8781641074365243818044) (lf 16711622825)) (node (lf 53332690001951) (lf 12013600816) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658288700) (lf 84671522406426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1335331) (lf 1026927929504596020) (lf 846761396367786010) (lf 1335331)) (node (lf 4362592287) (lf 8855211866882985787432) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041039229092) (lf 108861181583374) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293455) (lf 127558113886300) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 6936615359831718608908) (lf 1204357)) (node (lf 95119098552453) (lf 1026926277485690944) (lf 990876586591256602) (lf 95119098552453)) (node (lf 70922862583857) (lf 9371810772940340330536) (lf 70922862583857) (lf 70922862583857)) (node (lf 132506789404901) (lf 81367283351572) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7527046286980775231620) (lf 3195229) (lf 990868890009862156) (lf 7527046286980775231620)) (node (lf 59927477755949) (lf 6346382606463792283672) (lf 15570878496) (lf 59927477755949)) (node (lf 16040845519) (lf 8486367060699206123566) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 103358119960618) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429708439) (lf 878300893584719896) (lf 78073915768846) (lf 14429708439)) (node (lf 103915996881045) (lf 6420178592157042720796) (lf 1071977664975962154) (lf 103915996881045)) (node (lf 8255152219) (lf 9298239993616737894484) (lf 8255152219) (lf 8255152219)) (node (lf 16443547829) (lf 129754385612908) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651873420) (lf 1008898684836642856) (lf 738671705970737172) (lf 990895282651873420)) (node (lf 33539064504349) (lf 9372026939125384740892) (lf 122059079286878) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 16577790088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824415) (lf 129751499767840) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 1044916486805815308) (lf 2483134469)) (node (lf 11342766215) (lf 1080980468130512980) (lf 1071965573300994074) (lf 11342766215)) (node (lf 1630403) (lf 7084387488397454164012) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 84665818284058) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 3457383) (lf 1062958373106712588) (lf 1543675923)) (node (lf 26941189349391) (lf 6862945483724127797272) (lf 130850474541088) (lf 26941189349391)) (node (lf 1744981) (lf 8264979113515059462196) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 103366105989168) (lf 1974385) (lf 1974385))) (node (node (lf 85231410240267290920763402) (lf 1143997877564981272) (lf 999877188910448654) (lf 85231410240267290920763402)) (node (lf 2023609) (lf 9297915703657241051164) (lf 120959567364144) (lf 2023609)) (node (lf 1810525) (lf 9372081032898448162936) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 76974941798412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218076311) (lf 1080958477897957420) (lf 127553281327124) (lf 122606218076311)) (node (lf 106115557187765) (lf 7084333437505344225310) (lf 1062971566440939614) (lf 106115557187765)) (node (lf 8657838113) (lf 1112479277309526028) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590897) (lf 120955406614570) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 738667307118886924) (lf 13355786375)) (node (lf 128104447402121) (lf 1144031962425442390) (lf 1071941382300352538) (lf 128104447402121)) (node (lf 1695949) (lf 8855392013067104190508) (lf 1695949) (lf 1695949)) (node (lf 68726792478765) (lf 7986298912) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371656237074) (lf 3359091) (lf 1071933685718958092) (lf 83418980840616371656237074)) (node (lf 1071961176664227982) (lf 6862999526919656341528) (lf 8781496945983028166692) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 9371810782835944980538) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8590909488) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477275) (lf 1080949681804935196) (lf 1044956069359222798) (lf 33537319477275)) (node (lf 4362543145) (lf 8412499009715336232988) (lf 15570305072) (lf 4362543145)) (node (lf 123709890928797) (lf 135800021909530) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 81372987523092) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793625) (lf 1080971124630487086) (lf 1044957169273520148) (lf 53328528793625)) (node (lf 139100905971885) (lf 9371810767442782191646) (lf 139100905971885) (lf 139100905971885)) (node (lf 7852630117) (lf 78068748386318) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 999902480496836668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122891) (lf 3195205) (lf 8191093036038052151308) (lf 122891)) (node (lf 90068884532267569981440010) (lf 1144039662764933220) (lf 103358119936032) (lf 90068884532267569981440010)) (node (lf 1941709) (lf 9298276000423524368428) (lf 1941709) (lf 1941709)) (node (lf 9298240007368016167084) (lf 135805658841120) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 891797398144368654) (lf 7822122132367603810436)) (node (lf 1466419) (lf 7896161310237346398232) (lf 129749620228138) (lf 1466419)) (node (lf 712729) (lf 9298167925027583557696) (lf 712729) (lf 712729)) (node (lf 8389599349) (lf 130855172726894) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569877) (lf 1008913529518686238) (lf 891797398547021844) (lf 51131384569877)) (node (lf 67623924883483) (lf 9150449837458353291292) (lf 8781650081564498575420) (lf 67623924883483)) (node (lf 105784551419033653416149022) (lf 103366106611772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067049149) (lf 846761401468289050) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11208532131) (lf 1144021519816441908) (lf 1062934181702795290) (lf 11208532131)) (node (lf 8523341883) (lf 6862972514117985091624) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021611172) (lf 999897533097164814) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227925) (lf 127558248104030) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1044913188270882828) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1080971125838446656) (lf 1071941381091885082) (lf 6641602578041397330052)) (node (lf 70922862567457) (lf 6862972516317008347180) (lf 70922862567457) (lf 70922862567457)) (node (lf 132506789404841) (lf 108861583679508) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961448981879698046982) (lf 3342685) (lf 1071933684510490636) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 7084252369413516525592) (lf 999920069864292384) (lf 59926403915789)) (node (lf 1843407) (lf 8855392014166615818286) (lf 1843407) (lf 1843407)) (node (lf 140203907735727) (lf 120958292295722) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214797333) (lf 954870333587488792) (lf 1044925283033186318) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 7895918118056491204636) (lf 130857453862954) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 8855464093750886432854) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 693631317556019212) (lf 974951) (lf 974951))) (node (node (lf 18144022454287) (lf 1080971124227833896) (lf 846758097832984596) (lf 18144022454287)) (node (lf 35738221977645) (lf 6346436652957855711262) (lf 129755660681324) (lf 35738221977645)) (node (lf 9371954918370892693662) (lf 130851011412019) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148555360443547838) (lf 90169080676388) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 303109) (lf 3309873) (lf 693631310576697356) (lf 303109)) (node (lf 11745419399) (lf 1135023663659057236) (lf 8707854079378573721626) (lf 11745419399)) (node (lf 178127595274244) (lf 9297996777246626889772) (lf 178127595274244) (lf 178127595274244)) (node (lf 7449960491) (lf 990890334647713818) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3244397) (lf 1044956069225005068) (lf 10134659219)) (node (lf 61026184060943) (lf 7084324427007554584600) (lf 1062939679261016100) (lf 61026184060943)) (node (lf 958549) (lf 8265006135112823734324) (lf 958549) (lf 958549)) (node (lf 70926084186161) (lf 120952453488688) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85232590957989897410068490) (lf 878294296783290396) (lf 78073915899918) (lf 85232590957989897410068490)) (node (lf 1564839) (lf 7084324429206577840156) (lf 130855172161584) (lf 1564839)) (node (lf 68725987057693) (lf 16577790003) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 738668413341433870) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 1135014320024813612) (lf 8117414150532183326740) (lf 122606218043535)) (node (lf 103916399665325) (lf 8855220868584682405918) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181492323) (lf 135799081664524) (lf 7181492323) (lf 7181492323)) (node (lf 70926889525313) (lf 130851011412010) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 108861046652940) (lf 13355901063)) (node (lf 128105521160329) (lf 1035951072684589152) (lf 999889283538255904) (lf 128105521160329)) (node (lf 1679499) (lf 8265105209906579554348) (lf 1679499) (lf 1679499)) (node (lf 13429734148749317144620) (lf 103358119960608) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321931657363) (lf 3539315) (lf 666610812995141646) (lf 86321931657363)) (node (lf 35737416622121) (lf 8855247886883911794712) (lf 1044956070835617828) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 9298276008120105762874) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 999902477677985843) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069845) (lf 1134992877333479452) (lf 8707863079980758712334) (lf 51129237069845)) (node (lf 8120639513) (lf 7084360458003596869660) (lf 990900782289879100) (lf 8120639513)) (node (lf 9298167940976811344076) (lf 16577003552) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889558109) (lf 846758102933405716) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 53330676293661) (lf 1135014320159031342) (lf 1071984264596013076) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 9298194927933650157598) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307766132963) (lf 78068748468238) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244301) (lf 103363220865084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171595) (lf 3342661) (lf 738667313292935180) (lf 1171595)) (node (lf 26941055131661) (lf 1117024662070427760) (lf 15569649696) (lf 26941055131661)) (node (lf 15906480269) (lf 7084360467899201519662) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 90163376422948) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 8781343811501069385742) (lf 7822230220957885309060)) (node (lf 417811) (lf 9298113859841822457880) (lf 990895278289027114) (lf 417811)) (node (lf 6510256153) (lf 9298239982621621616704) (lf 6510256153) (lf 6510256153)) (node (lf 8389566549) (lf 13288603767) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386186389) (lf 1116979578335592478) (lf 8707556838504631844884) (lf 103914386186389)) (node (lf 138001528627387) (lf 8412670146501176623132) (lf 127555966337084) (lf 138001528627387)) (node (lf 123710025195735) (lf 13288669303) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104127525053) (lf 127553684701210) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 1008913531397734458) (lf 1044925283838492698) (lf 1351717)) (node (lf 12953575611) (lf 9150368779262130241576) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 1112518859862933518) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490073) (lf 129757942448236) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3293467) (lf 130851011559534) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1135014320964337722) (lf 990876586591207450) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 7084387486198430908456) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 98415821193230) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1206988891270258698) (lf 3293515) (lf 999876089398771724) (lf 1206988891270258698)) (node (lf 33538124898317) (lf 1135043454868357240) (lf 999902477677985824) (lf 33538124898317)) (node (lf 1695943) (lf 8264979110216524578862) (lf 1695943) (lf 1695943)) (node (lf 110621361578709332567834702) (lf 990882084149420068) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893331) (lf 3539327) (lf 846754799298019342) (lf 10268893331)) (node (lf 1482805) (lf 8855446045267516456984) (lf 122059079008298) (lf 1482805)) (node (lf 794649) (lf 8265105231896812109908) (lf 794649) (lf 794649)) (node (lf 16712114405) (lf 1071977664975962163) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386137229) (lf 774711504212951080) (lf 81367081943060) (lf 103914386137229)) (node (lf 1126003273486450842) (lf 8855446047466539712540) (lf 127558114394204) (lf 1126003273486450842)) (node (lf 140202833862863) (lf 122054918258739) (lf 140202833862863) (lf 140202833862863)) (node (lf 9335178535360133824700) (lf 9127149600) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3424553) (lf 666609712812425228) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1144019867797536832) (lf 1044938477978222618) (lf 8412526040113757855876)) (node (lf 96718788228421268288241712) (lf 8855220876281263800364) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136905372803241) (lf 1071938082557026324) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13892837519) (lf 3342687) (lf 1044938477038698508) (lf 13892837519)) (node (lf 130304812884109) (lf 6346391613663047041048) (lf 1062971565098647584) (lf 130304812884109)) (node (lf 131956429406412) (lf 9371954891426951331886) (lf 131956429406412) (lf 131956429406412)) (node (lf 140203773255855) (lf 129754385449002) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828746454143238280) (lf 1035935126880305176) (lf 990869989521440782) (lf 828746454143238280)) (node (lf 516147) (lf 9371657643955939688476) (lf 108864268107824) (lf 516147)) (node (lf 16846135515) (lf 9372026976508780085344) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 846753704886894604) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915351) (lf 878300894926897196) (lf 1062930883167993876) (lf 52228882915351)) (node (lf 68723570810925) (lf 6420241643651337650206) (lf 1062977070173093980) (lf 68723570810925)) (node (lf 53332690051105) (lf 9127854199) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841345) (lf 127554355789860) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 891797398010150924) (lf 11074117765)) (node (lf 26940786663461) (lf 1026938375871692886) (lf 8781650062872800903194) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 8855301941074556616748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 1062934182441615386) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3211631) (lf 8781650055176219508748) (lf 1220629)) (node (lf 131403384938639) (lf 9297933715856727310360) (lf 127554355068964) (lf 131403384938639)) (node (lf 134155184283858) (lf 9150666023434607001652) (lf 134155184283858) (lf 134155184283858)) (node (lf 16175177961) (lf 129754385449008) (lf 16175177961) (lf 16175177961))) (node (node (lf 8043492070650799079562) (lf 954848892238331932) (lf 846754803861651470) (lf 8043492070650799079562)) (node (lf 2023575) (lf 9150359765465805717532) (lf 120954869743664) (lf 2023575)) (node (lf 12839492372788973043740) (lf 98415821258766) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 990869992474640398) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459918) (lf 954858787842981934) (lf 999907978860281876) (lf 999903581552459918)) (node (lf 106115557138605) (lf 7084387480700872769566) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772475619) (lf 1071933684510515212) (lf 15772475619) (lf 15772475619)) (node (lf 70926084087873) (lf 122054918258736) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 92919001325703) (lf 3309885) (lf 1071933684510359564) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 1135030264486920288) (lf 13287899168) (lf 1044936279962452104)) (node (lf 1794243) (lf 9150593961442522431532) (lf 1794243) (lf 1794243)) (node (lf 139104127639725) (lf 120954265763872) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525703317) (lf 3449251) (lf 1044916486940033038) (lf 117108525703317)) (node (lf 62126769446957) (lf 8486340027006813945880) (lf 127554355724324) (lf 62126769446957)) (node (lf 712789) (lf 9371900858127027437632) (lf 712789) (lf 712789)) (node (lf 2056403) (lf 120959568076892) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477269) (lf 783713205909569566) (lf 127552879329294) (lf 33537319477269)) (node (lf 12953526425) (lf 9150422815860589019164) (lf 8191345264005464424508) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 9127223338) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68726792364093) (lf 1062930885047582740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516225564) (lf 954870335466537012) (lf 738675003700281370) (lf 10625756967207516225564)) (node (lf 1564735) (lf 7084324435803647606824) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 846754799298174990) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211535) (lf 130855172374638) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9518673074317735018500) (lf 3440927) (lf 6051171644292049518604) (lf 9518673074317735018500)) (node (lf 99517145063587) (lf 963877535526600768) (lf 84670985617434) (lf 99517145063587)) (node (lf 17114325151) (lf 8265006128515753967656) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 81367283269652) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11611119757) (lf 3277145) (lf 76974404222988) (lf 11611119757)) (node (lf 26941055082509) (lf 1144052853146370172) (lf 103362683437088) (lf 26941055082509)) (node (lf 14966972615) (lf 7822284274044454305838) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 98417297588260) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546515) (lf 711652313336627224) (lf 127552878542862) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 9298239960631389061144) (lf 13288603690) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 9298185950421209350228) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 1071978764487606323) (lf 16980549845) (lf 16980549845))) (node (node (lf 846763051944411276) (lf 864783496760524840) (lf 127553281196052) (lf 846763051944411276)) (node (lf 35738222026797) (lf 9298185919634883772444) (lf 127558248611934) (lf 35738222026797)) (node (lf 122610245099679) (lf 15570370611) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 120955406614560) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 891794099475218444) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 1008922877850550356) (lf 999907979262935066) (lf 6912598055)) (node (lf 12953567420) (lf 6862999537914772619308) (lf 12953567420) (lf 12953567420)) (node (lf 1117020816129425576) (lf 738675004706947098) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155209) (lf 3359079) (lf 990900779068653580) (lf 1155209)) (node (lf 129754989961356) (lf 7822131139562495524888) (lf 15570305056) (lf 129754989961356)) (node (lf 14698602707) (lf 9372026949020989390894) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762365821102) (lf 8590352426) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101165338624136) (lf 1116999920173121560) (lf 846754799298150414) (lf 101165338624136)) (node (lf 1564857) (lf 7822176177757792567324) (lf 1062952873400696880) (lf 1564857)) (node (lf 14967070875) (lf 9298276037806919712880) (lf 14967070875) (lf 14967070875)) (node (lf 136905708437736) (lf 127552745177100) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86441664369572614550765582) (lf 1008900883859898412) (lf 108861583654932) (lf 86441664369572614550765582)) (node (lf 95509714830349899919622172) (lf 8264916051025648255006) (lf 1071977666184069212) (lf 95509714830349899919622172)) (node (lf 8657838173) (lf 98415686189068) (lf 8657838173) (lf 8657838173)) (node (lf 70927023743073) (lf 9127198762) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 8707556834106585333772) (lf 2617368583)) (node (lf 1333096279248805926) (lf 1117010368419266646) (lf 127553684635674) (lf 1333096279248805926)) (node (lf 647179) (lf 7896161321232462676012) (lf 647179) (lf 647179)) (node (lf 1941613) (lf 90167939727392) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3342703) (lf 127552745111564) (lf 46732801187861)) (node (lf 130853629116558) (lf 7822203197156533583896) (lf 891816091318714404) (lf 130853629116558)) (node (lf 1098999269653364884) (lf 8855301948771138011194) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007667) (lf 135805658841136) (lf 1007667) (lf 1007667))) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1062958373240930318) (lf 1286173)) (node (lf 3825639465) (lf 7084333436405832597532) (lf 122054381387824) (lf 3825639465)) (node (lf 123709890977949) (lf 84671522562074) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816699) (lf 1071934785767456782) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749213) (lf 1026927929101942830) (lf 1044956069761875988) (lf 35736342749213)) (node (lf 139101174472877) (lf 8265006123018195828766) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 666610813599121422) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9127854128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756688309476966532) (lf 3408193) (lf 6936714439023520940044) (lf 756688309476966532)) (node (lf 90068884478223274941366282) (lf 1080989267981631588) (lf 129749620178976) (lf 90068884478223274941366282)) (node (lf 1925259) (lf 9298185928430976794668) (lf 1925259) (lf 1925259)) (node (lf 139104396091565) (lf 135805524607008) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626117) (lf 3219847) (lf 693632410088325134) (lf 99516339626117)) (node (lf 11216124826914795126824) (lf 8265006119719660945432) (lf 120952453464106) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 8412724209487914467392) (lf 8120967255) (lf 8120967255)) (node (lf 1728691) (lf 15570878643) (lf 1728691) (lf 1728691))) (node (node (lf 51131384602653) (lf 954849991749959710) (lf 693635708623208468) (lf 51131384602653)) (node (lf 16711622809) (lf 8265006121918684200988) (lf 990895280705208380) (lf 16711622809)) (node (lf 69825498701855) (lf 9127780400) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852565098911132447113276) (lf 738675010411200538) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2885984291) (lf 1080971125033140276) (lf 108861986177050) (lf 2885984291)) (node (lf 8523358271) (lf 9297933724652820332584) (lf 8523358271) (lf 8523358271)) (node (lf 1062977070778040484) (lf 990869989521514510) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326223) (lf 1062970467466182748) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 891790800940285964) (lf 1335429)) (node (lf 125905692598437) (lf 1026927930309902400) (lf 999883785980215322) (lf 125905692598437)) (node (lf 35738222010401) (lf 8265096200508301541416) (lf 35738222010401) (lf 35738222010401)) (node (lf 136904835916005) (lf 98416223141908) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1171471) (lf 3244381) (lf 999876089398820876) (lf 1171471)) (node (lf 59926672416781) (lf 6420169582758764707864) (lf 129755660517408) (lf 59926672416781)) (node (lf 14966972559) (lf 8855301942174068244526) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735783) (lf 13287972906) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642887) (lf 878304192119652376) (lf 738668407033200654) (lf 14429642887)) (node (lf 134702859460773) (lf 6862900449926877265948) (lf 127558247759914) (lf 134702859460773)) (node (lf 6241869851) (lf 9372026969911710318676) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 130853897240686) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651824268) (lf 1008913530189774888) (lf 1044925283435839508) (lf 990895282651824268)) (node (lf 68723570860085) (lf 9298275991627431346204) (lf 130857454583918) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 129751499767859) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 130851011412000) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 106501) (lf 3408175) (lf 8707529812508821061644) (lf 106501)) (node (lf 15503532199) (lf 1080980471888609364) (lf 108861986963482) (lf 15503532199)) (node (lf 1728707) (lf 7822257251347178405932) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 846761396367941658) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812111379) (lf 3539303) (lf 1071965572361469964) (lf 1812111379)) (node (lf 61026184060971) (lf 7822176175558769311768) (lf 90163175047204) (lf 61026184060971)) (node (lf 696403) (lf 9150422829054728552500) (lf 696403) (lf 696403)) (node (lf 70926084202605) (lf 135802302988336) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 85232590831888008332066826) (lf 1144021517937393688) (lf 127552878673934) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 6420241642551826022428) (lf 122059079008304) (lf 1564851)) (node (lf 68725718605853) (lf 16576307232) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905708339384) (lf 666610819303374862) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 105014032031887) (lf 1080971124496269356) (lf 1062930883168043028) (lf 105014032031887)) (node (lf 106115557187757) (lf 7895990176750040891422) (lf 1071978765695696990) (lf 106115557187757)) (node (lf 15101321437) (lf 98415686270988) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590881) (lf 122054918258730) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 76968632778764) (lf 10134610055)) (node (lf 101716168319113) (lf 1026943869671735392) (lf 90162772344864) (lf 101716168319113)) (node (lf 1679555) (lf 9150539918246993887276) (lf 1679555) (lf 1679555)) (node (lf 68727060930661) (lf 3422945312) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 5682263785514463297550) (lf 83418980840614172431630340)) (node (lf 26941189365801) (lf 7084360455804573614104) (lf 127556637720612) (lf 26941189365801)) (node (lf 118211661586583) (lf 8265105217603160948794) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 16576938032) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521691) (lf 1080971123422527516) (lf 8781641049076476379150) (lf 51129505521691)) (node (lf 4362543129) (lf 8855220867485170778140) (lf 1071986461069115440) (lf 4362543129)) (node (lf 139103322218701) (lf 9127223328) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 738671711876317204) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293663) (lf 1116988374428614702) (lf 8781650059574266019860) (lf 53330676293663)) (node (lf 139100905971869) (lf 8855392005370522796062) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693605) (lf 98415820406798) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 127555966402620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 3227973) (lf 1044925282898968588) (lf 221195)) (node (lf 1417261) (lf 1117019164512288870) (lf 13287948320) (lf 1417261)) (node (lf 1679501) (lf 9372062976718496792620) (lf 1679501) (lf 1679501)) (node (lf 8855504637150434525356) (lf 8590352416) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957885309074) (lf 3441021) (lf 8117261024846317568014) (lf 7822230220957885309074)) (node (lf 434227) (lf 8265096191712208519192) (lf 130849266073642) (lf 434227)) (node (lf 8120885273) (lf 9298194946625347829824) (lf 8120885273) (lf 8120885273)) (node (lf 8121131093) (lf 135805659562094) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569869) (lf 1026927928028200990) (lf 8117261028144852451348) (lf 51131384569869)) (node (lf 94905178124558541550665770) (lf 9298023790048298139676) (lf 999902479959965756) (lf 94905178124558541550665770)) (node (lf 105785658228184424664186910) (lf 103363220791356) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104664527069) (lf 108861987029018) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15235063971) (lf 878307492936286266) (lf 1071941381091754010) (lf 15235063971)) (node (lf 4228243487) (lf 7084333443002902364200) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 127552878698510) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 1062971566977810526) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 8707502790911056789516) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1116998270033264704) (lf 84670985666586) (lf 8412526040113757855906)) (node (lf 35737953509409) (lf 7084333445201925619756) (lf 35737953509409) (lf 35737953509409)) (node (lf 136904835915945) (lf 990873288056397844) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593097067773902854) (lf 3162463) (lf 76974404272140) (lf 9961593097067773902854)) (node (lf 59927477723149) (lf 7822122132363240767512) (lf 127558113525792) (lf 59927477723149)) (node (lf 1974479) (lf 9298113871936450363438) (lf 1974479) (lf 1974479)) (node (lf 140203773485287) (lf 135804450734122) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3825475609) (lf 963877532842246168) (lf 8781388847497343172622) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 8264852999531353325596) (lf 15570305066) (lf 9002857885867424759956)) (node (lf 6107586587) (lf 9150666042126304673878) (lf 6107586587) (lf 6107586587)) (node (lf 974935) (lf 76974941011980) (lf 974935) (lf 974935))) (node (node (lf 52229017165851) (lf 1116999921246863400) (lf 108861583605780) (lf 52229017165851)) (node (lf 35738221977629) (lf 6420223629252828135454) (lf 130855172309102) (lf 35738221977629)) (node (lf 9371950412022486253726) (lf 130853897306222) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1148553160883421374) (lf 846766899026427940) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 6051225687487578062860) (lf 9463472261)) (node (lf 15503581351) (lf 1135023667417153620) (lf 8781641055673546145818) (lf 15503581351)) (node (lf 127008023044231) (lf 9371783753541599313964) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181459499) (lf 999897533902471194) (lf 7181459499) (lf 7181459499))) (node (node (lf 10403094675) (lf 3260781) (lf 8707854071681992327180) (lf 10403094675)) (node (lf 61026049810471) (lf 7822194189957278826520) (lf 1071946878649974820) (lf 61026049810471)) (node (lf 696341) (lf 9150449850652492824628) (lf 696341) (lf 696341)) (node (lf 1657395039200723052) (lf 135804450734128) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 102815008792731) (lf 783712106397941788) (lf 8117414147233648443406) (lf 102815008792731)) (node (lf 1564823) (lf 7822194192156302082076) (lf 13288603696) (lf 1564823)) (node (lf 68725718556701) (lf 135805658841139) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833435) (lf 78074452721678) (lf 8523833435) (lf 8523833435))) (node (node (lf 122608365592719) (lf 878300895061114926) (lf 8191201126827155750932) (lf 122608365592719)) (node (lf 139100906021045) (lf 9297942726354516951070) (lf 139100906021045) (lf 139100906021045)) (node (lf 13060772241828668530722) (lf 999897532962947084) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 70926889394241) (lf 9127854122) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 990868890009731084) (lf 13356032135)) (node (lf 828755251310133384) (lf 1080987068958376032) (lf 127554354970656) (lf 828755251310133384)) (node (lf 1695939) (lf 8412679162496524402732) (lf 1695939) (lf 1695939)) (node (lf 13429788193594314407980) (lf 13287972896) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516071190675) (lf 3252619) (lf 666610813397794830) (lf 99516071190675)) (node (lf 62125695688745) (lf 9150395792063801491480) (lf 8781641061171104284708) (lf 62125695688745)) (node (lf 1108003719927611542) (lf 8265096213702441074752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023651) (lf 127555965780019) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 8781650056275731136526) (lf 33537051025421)) (node (lf 12953526453) (lf 7084387479601361141788) (lf 999907981544636476) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 90169080700964) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 108861584375828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293657) (lf 1144009972192886830) (lf 127553281982484) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 9150666011339979096094) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474425509) (lf 98415820488718) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260685) (lf 120959567724636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1269899) (lf 3162443) (lf 76969035513868) (lf 1269899)) (node (lf 59926672416811) (lf 1135039056821846128) (lf 129749620228128) (lf 59926672416811)) (node (lf 1695823) (lf 7822230230848925761582) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 98417296932900) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3383707) (lf 693632416530776078) (lf 1237015)) (node (lf 1482931) (lf 9371900836136794882072) (lf 127555965780010) (lf 1482931)) (node (lf 991317) (lf 9372026958916594040896) (lf 991317) (lf 991317)) (node (lf 8389566517) (lf 16577511552) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572230805) (lf 1116999920575774750) (lf 8781343814799604269076) (lf 121506572230805)) (node (lf 138001394393243) (lf 8855392004271011168284) (lf 8781713131959281877052) (lf 138001394393243)) (node (lf 140202833862875) (lf 16577511560) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548161054703836) (lf 1062934183582466074) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 29140078370853) (lf 1026927929907249210) (lf 8707601877799440515098) (lf 29140078370853)) (node (lf 12953575599) (lf 9297942731852075089960) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 1071934784022142990) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162395) (lf 130857454076014) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p38174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4daa51c33f086152864e58269135d526e39984d0921f02dc09b486d921e21b2966d4a50109243e03f921f00f6427ca50807f243e01f489e92cd268e526c76b85b7038624e42aa896f0a02139c27f890f12e225f49df836f0db21ccaa4dc19d25054f76007808327ba1f2a966c07f243e145c03d909f02c201f489e80712506067496688ef0fce526c00080072959526e03e913d00e2009c00d8465013e027424182b3267e4d3ca51858308854b3628b81610fb620040418003026d21d6477887490db21b403e913d25f201fc90f845d08ca4a0c0ce84a729364b344b382c126b5526e03e82cf0d32526aa3cc3ff28f152be200843106660702a56c083295704dca54d3d70fb1529e25584dea94b1f8c435887c90db01fc90f807b213e21b4a50c1532505270601b808290db21b40cc807f00fa27049ad92cd293f102c165949d86860702966d4a11daa1a5ca4d4ed588ba119425349c180f601f40589283227a4be484f8071004a004c33f848505820b3c05189cb127e1f9c47787db293a09dc1418287259a4ccc1e883d7138608740ef806d122521b603e913d1daa4be403f921f08da01ec232949f2506070c05885690b2a04540e083e7080e100420594a126b60b044ef89c113b6272c4e1873b0f220dcc0ef88fd122623fc036886d13160d5421354a188de1194a5054a380fa44f42378465090a4d6ca50c6af0d8a4d52a4fc1cb004e006c2328443267d527603d909f00e2021aa4dc02700361194222933e908b239c422485991fe2162a4cc07b00fa02c4252806d14c2077c496549783ae243aa4ac1d303be25caa49ca6503be24c2a48c3e907d62702a47c23305960cbc130548d88160b2aa45c07f00fa01ec830903d03524032308c61d0c2152260b08f6c8c2308dc308548792b21ea44b0548582a645faa3ac5dd0de1189639086250e61506e17c83f302661c641ae8101283551ce2008430a8db1c841b687050c4e1cc252dc40d0d591346a3684d085ab01f4114822d0456296c16a89caa83706b4195941b101d51b6a36947290971024a3a47d58faa212aa41c2f7061945e639187430f3145be03f807b22de520c819815322f1520e03f807d034a067c86b544b8ab201fc03d944aa90301fc03d8023002603d407c83d7032946364b687c312f145be03f807d21b246340d4916ea8ff23fc470547da8fa1ee43da8a1aa8fb29fc3e18a22a8f7074ca3b898085ab1a5c20682d49053234c414547980fa10c419882caa8ef01fc03e858b038551d603f83010e9e0e22a39ca270f8a29a2472c8e711c951ae03e946aa8e31c343c1546f83aa25b2191c2ff064551b63d587ad142151ae34e82cea8d3514c47141c7838e29943dc8a10838f1edc3e28a228387070c19f81c6a8cf057481e546583c6518e3ed946191de20520e5c40f0395517e3888782a8bb100c218545ba47642f40a9929e839701fc03e8115039522d646988b4a8b31c84383945706621cc246ac7210e160d8c39847d78fae235436854578b821842a2ac86f28a723d442154518e9e1e72a27c7d7109a0caa413c8e7104d22be47f88ae91a3234c468544d82da45baa25c3d1032951263748348a88f18141a454458e2a0c82a21c07f00f6008c00983c901f20642a20c86d084950fe10e85f2a87b50f43de87a3144d50f651187b1151d1ff60b0815323151f4e3e987fc8397164c0e5543b86021c8c3a786f0a8731c742dd85faa86f0bfc18e432185fe0c82a1ac07b004a004c111822107aa0abaa19d43125ea0a7483f543185060a1484d542f950e2a2c3d38a1ea85b0a7c97543f187e209a439e837785f20ddaa15d2c920da50a614592b685a31d0c3cd42cf859e0cf41685427958a13ec55f47f791961fdaa12c4ab09991e2629481468f0b1e2436a8784a8231c9c08684ab09b9438e18083808f0f1c3c3c345f58e4250422f7c7250476172430744cb8daa1b9c26544338bde1b5c2fa412f897212fc8714129825e0ccc094442f88660cbc217542399f634bc3d38d30a843100c3ce541f917a21de46f8876a83b0da439b541b91ce2142a0cc4350889505e390836d0e6d13465458a610f66287a133c267067e1e7a264c4c90db21342a0ac6d50dce131aa07c10d0259099e39184dd0dce1e62131c2630662099a39ac36d0e692beea078afb160a1394584541386de1cdaa08c36f0e69503e57a8b0109d22bda57ac4ef09f62bd2a06c7070e5d502e08a8593081e1374373879ca81300d41478085280f0bbca02c7db11de20ea137c07904dd500e476882ca8030d7c21653ff8fbe20ce46588988f9f1f3c41953fd8c8611c240fc8a5103d4fee29586f0a7f31b0c3218676905f23bc41753f7857a02829fac0a127ab4f5441753f38a5e11c29e8c03527a202160398084a7e31b1c33b53ef8c7a0adc13753ed86da4fae3828732814301d405053e986da097a9f3c36708614f9635c865ca7c718e432e53e18656210447f884ca7bf20b49eec8ed0fb14f6e207874301c54f663ec87e591da1f929ebc8ed0ffd4f5647787e6a7a7230445287e0a7a3082440ec7dd11be2072071c7230b161e7206ec0dd01c600ba9e7c725046e0d229e6c4090e9e0e129e5c49901514f261b3812aa78f0d9c09646a58e461a949e2c23f0c254f0e11b860ea783023c0cb53bf821a13729dec5bb0bf108361068215005d) (ReplayFast.packedGroup 6 0xe061e187490f010c7618083bd063e0c741c08049042202fc017473786021cda49ad42f126a288c3d08a26926b1eb43dc8a8e926351f450f8a870f7a29ea496c07f00fa070a444c88908a51cde20383808e671c84399430d8e421cda038c071061a129403e8027220a4994237846510da51e435792810582277c4ed87a313a50c36013807d220a01fc8f5807105aa070c93d81a9130225cc4c287a510d9072e25a855c80e301ec03e80b10026006c1864027804e01c40e5944b094a21b449694bb0b6e5324a5c8431088a25542019486925b01c401381cb085e0eec1e79479295e512c03f807b1272259c4b2896b04d241fc0a992008397009c03f807d0396070ca5d949512e50b5623684650b3651bc2ca41cb80f601f4058846d0026006c23294af061a166a038c1cb00e2009c2378465094a51e4a64945d0d5d01c616a807d004e01c416789db039612942db8a7f085e52e4a64895d08620f341dc84031376281454782690d064bda186d45d06ce0d9403742d580e201fc03e81c305a9072e038949514c9009e0388027061a072c5118a65151e1ecc43648fda8fe23f2485c7e7109b23bc45d484b8a0a287a421c50512591cae282895901ce13e451c41cb804e072ca5f830d10da1114268430d839652fc0138071061a1294436872b088a210c54187ad14f5210e3d888428e5750f453f44458e424faa186c1cb297e01fc03e81c3004e01c45118a27061a246408481c1068216dc436844502550c360e5807f00fa070c2c2830c884301fc03e949e8397009c038846d00fe01ec232886d03961084511896d144e52ec2cf85b70e4e52e44a18191088b01ec03e80b1094a286c3d48a1f038e1112210c86d00e211b4232842103a652ec2cf87270e562a3c49a84a5038e2a0c421c7c315151cae39387ad0f6212944948a7f038e29ea210c9850f6252da0e5c86d004e11b4232859b297625cc4b687b31309009e013845d08ca072ca3b84a68397072c50a807108421caca3d89308e57072c50a8421298e01ec03e80b110da009c391872b231a4fb44be472b90da01fc03d81d3039e52ec494890b0b6e1f0c0c8892d088b52c4a4044218396285448c896d2976160c186c4f514190b56a5d89808397072ca3b80270e4601c443682d5130251f4a5d8a870b060dbc3998a510e12139c51e42d590da072ca3b80270e46071c16a918d12f90b5616a81cb004e073ca5d85830b6e0c3452687c314910c3603f807b09e625640c880e709ce28e216ac1cb28ee1c8c038807f00f6288c4b694bb0b06071c50685b7143e13a4a5c8a091286039c0c841cb9daa009e038807b0026006c03e886d004e129450a81cb016201bc16a949328da52643e2949685ab16d45084027894a21b42da886d28d6212c391807100f6009c00d846500fa299450889fb0e865244210841d05f202c4036899505aa071c5308719049e208c47f884d065603fc395830d09e613fc0958a43145a0cb4197870f09561bc416884df0c121112186c0c7049e209447a8843061a13fc4f480ed1459071e1b793ea80e31d5c038941d292a3b544b08a1129361c8c43681c70f7228b453094130c4210ec52b549ba92a01c44b08a1114d21e9c4364961a83a0d9c218840312c15076a4a941d00e2526c0e58a150806212c0128013124227ec4b981cd129e10bca3c8431079a0f241b2821d135e52844f48995296b07fc95b549b80e25254a4bca4309ea2482a4ac5b510d950764b0941ca8df01fc03e8401288704540e0541d80e211b403f846500fa28540e194bf0b2a0454393845d004e006c232886d09a2526c39b86d909be111430d84a6942b285450894951241285650a9497123128560ef946e9383189c39a496180e211b4232886d295e166ca5d89730f4a2612038c071142a52ec43694b50eae01fc03d85b72972250c0c884a5143650f42c18a0d09ea139c48c80e7141101c650a94bb10da1d5c237845d00f601f421794c908620d0420183fd00e216dc05884a5298e27044b08733283a52c4383870b04b6510c33982ad07c527063d087b51505258654587a314f501c650a94bb00e216dca5c4071a9922854a5d84310806046c1a0842f296a16840f5881511de1f6c2db8961033a01ec03f904300e227024b0c86d0eae01f4899875f2272532c4b087a10f4625644aa86c72839532e03e846f08ba0f3433c86c7226d53261b28367298f01ec009801b00fa531603780b0942b21b450a94b512da12944bc87a30f6a26144be94c388060da421854b980fe01eca5c904302da48521bcc2f902660de2a60c2f906f12856a5f9477296a1d5c43694af144e50f43d08a1b143e1c8439b87330c421c2450a843b141152fe03f807d297b0ccc19781c0a95f01fc03e94aea96b21b43de87a7296a51dc2528a82a96b21b43de94b5296d52e60a981572129515647f88fc884f515421354b5839e074ca5a84110eae11bc22e807f00f60094009807d10da1ef43d387b9016212944aa892914f62a0c0ca819100da1c841b7884b01ca1ccc1ee87070ce6088c15654b58b6e52d4a5c94bb80fe01f4a5d9217033a44d2a5dc07f00fa067c0d290f2a97321b43de94b7894a25e2a5ac07f00fa16dc0e141c78822071c03d807d14c202c4a59c7210e121ccc1b794b08e6b1c8439a54b18026006c384873306da01baa56c51d0352)) (q (ReplayFast.packedGroup 6 0x54ce301862caa63014c03745df83ee177aa97c797069154b6394811b0a1954ae25c843caa530b0413755278a222222a92c1f5005d241e4308906aa4705cc0198088aa43197c2288544aa3f130421e551d919a1a2aa8dc51110fd546628b8852aa2f02fc0a354f98c061ab2a75c51d11b952b614b9430a957124422145df8bbe17f42e654878926016c05454598fce1f6ca18c0370109506e31c93ef856a09c29dec59b15eb1d3c204838294a306a446b89fb800e027a484c637057a1a3247fc63910a523d602d887091e712fc21e48ef8142002413748b1916222943b648ed860253aa473c1090259237e03b8a5091bb00cca5548db852a53e246cc1cd2835235e03b94ac91a709e4a1847fd82b21ff2133c72304cd232e2848af484db01e4136427380f209ca462c71d277917ee38e85fa8bf31c742fc427580f209d2138c07904e122a603c93ee8e5b1c6439647918e361e423c9c71b0f251e3e38d878e827b01dc09e413580ee04d209dc077027504e603b8138826f01dc09b40a380ea028a185c2f706150c3e17b830e813b01d404e409f80ea027a041c0730105021e0398086811301cc04448858602521a438c49113f521864388860905721c4415486b91ce2212427c8e7109d003e435800e90d321ac434483590d620d2410c86b1041202643588088ff721ac3fd47ef90d61fba43fc8ef10fd202e454880a915b234c45648ab91ea235a452c8f511e5216e47a885a901b23fc406489f914a2422433c8a510cd223e465888e8b7f237c2df44a991be12a23e6c8df0f99223646f888c90a723b442947cb91da1f2a445c8ed1189221e476889e8da32374368488591b21b42441c8db0da116fe45585be8953222c2544453910a114a440c88308a521fe440845290ab221c229485390fe114a195c85506552146429832a909f214419547d1909e0caa007c7d1001d1f363e6800e8f971f2c00741c78e42071a308c7250c2125ae258896a85a31c8c168462586da189230bc61728b1515e3929456a8431c8ca10478980fe1e22a05c7232815504e3909412a81b1c84a06414980fe05220a2c07f0289052e03f814a829b01fc0a64449886a1122220c43508814f2e03e93ca815301f405447998e461e621c4c30107110e1e18083868f371c8c3cd414780fe051a259c4370965025603d80948e631c84398472f8e421cba3cfc7230f3d0c7e17f831ea78b1c949e246138e4a184a306c7250c194f0e39293c28c1f1c943074447886a111a221c4350885173621c85cc83f70c0c0fd53bf8e4e4efa26dc72709b5138e39384e289bb1c9c26e44e18e4e1382530c6e314c1228e46588a2a95701cc0ac80b729560222a8ac49108e1541e2939506919b229446655138f1a1a32a88c2b30d15543e02880530691543631b868c93b71d9c2a242278082276a10fc2590691005e1138017043d542e214835f06ce03caa84c1b30691541e29286f0aa0b525c354550384ba0d22403c7cf100d215e195887110ad20064778800a8c307ac44ad461112954062e78632a9ff010c12d8226a4470abc11351eda3da416c8228157214547b68f6815302da488a8f6d28502c247b2a7cc29729f11f6e47787daa9fb10dc23854fb852e09f498054f984fe4202547c07f151d4f3618093cca9ef284c51487ab1441226644c88cb10f153d6291855ea9e71d343ce54f18ece197aa77d40505e553b6a0282f0a9d7521c2b143858602101c1c254e9a9d205ac0aa816f209153a6a74817702c640f2a74d05f02be47c2a0ec44d08961d9ca0e44df8e4e1b6426f54e78b661512a72c3010709538e1b9926ea88716542059442a9c31bc4a4b843908e1537e40c81e0a9bb0cc416654db88320bc2a6cc41b075d20fe435883ea9af12ac378541da83a197a46bc8d70da12a2e5458b76a9ab01140bd94d3817e03eaa4fc01f0441204645488108fff13dc5b641e58ffe527c0f248bb917623bca28444f889e021aa68c5b10a85533e01084708fe723bc3f954cd867e10a2a65c7df103207aaa64c11d01a552ee36284a6a9731654393811509bd52c63ed88ef102a52c2a5bc0d90feb237c3fa423384660b32a58c1e10a0e5252a57c0ad1fd10e0e1808382a94f1ffca4fc8ed1025206e435881aa937525c23854998e4e529aa4bc64b0c921bc2a4ac41903cd524e1578b3ca92300ac23854878e920e0aa40c4390de1302e0578f8c980b302c1c68c04905b0ebc41688ed10c551fe2d28544a8fb500c45c490f889e112c487547b8b56079a432c8cb10c951de14a829321691f8e43587e2a8d70c1c08d80f29033232c40c545190760bc2a25c82d11da20e2a1ec8ef112922ce45988e7120550be39384dea83b22fc4198544a7db148c2cd53eb8e1e1e0297bc16f0a89463603f80bf0f112a3e05f852f028d2a2e0478c4a950f113451c4a838e4e1c8c2cf4a7f8e4e1c8c2ca4a6186721bb43074a5784ae01ba528c153137602dca55480591962012526c0552831292616586b2947328140424a278cbe288e460889a941b0c14181802e940b4f4c32f49fb8c0650620efc11b03be01bc12282f2907b229441e49e98046005423e809493b70974092806e937701cc01981650105230645288c08b3b0dac09645998b3a11842cc499588c611ac2cb49818d361a54238496b822213724b0c723081251423cec7230f39) (q (ReplayFast.packedGroup 6 0x1cecb43876d114a2402580cb091a362c042828b049a37142c2838d1a961313b427984f5161141be14b8291052a41bab04c6f92c115b1e39287230d5134360af80869a130174a0c4d07809203ca57dc46708da0cec0308a0c91972bec4658d0709e213ac6864d079a1213f468d48cb8a06232c27b8d06ad8b543c03756c389765af2b4dc47325ba12e423b907708e64b7492f816d2d361f7c419847525c616c42a4875f25cd5b0614b86b90cbd587eb0f87dead3711dc83b803708ea5a6c97156bf93f604dab5ec1732d3e5aee9ff8542aa770154221456780f254ea2b0c56108b2159ab4dd69b0109554613f82b505e220ec41c882f0fca5544b0b56b985e220ec41c87db0fca0214000809cad6f054c14b8086ad6b0ad495d56b3806e5962b58c78d0af15abe3f188ce940b281404456ad89765512b55c8990a8d21a6434889cad530b0497256a7824a0c4407956a584fa09b2b51c7e10fda0214000809ead4318e4139569f806605cc041569d82c2577ab4dc28b25755a6610e82210c42235233ec79f0f320cbc36a87328ceb19d422d867cad2f1a6411f860ead2b14bc0a447478b06508437393be847300bc506823906911d163a2874708e15a4e1b7812c87f30fe43c756918022007c112568f856e09c2b46c05510e15a2e3a094c0ad131bf429f876cad0f1cec3c756858daa1b642c184dd067e1e72b41c6970f3d5a064c0879aacff190c33c567d8e861e72b3dc6c72cf311d4253547f8a2251fab19c07503521474b19809eacef148c24a8470aceb00d4b39c29d010959c60008082acdf216c4124827904e23dab36c4b32b0159ae45c865e932b118c4ca8595081e1e6ab34c829108d57f6afe9516accf565c0a3566588d619dab31c5290abd5986235855eacbf01140c48094acbb14bcb2dc17b2a2d59660b68082acaf14a40a5462b8e4218aaabfc67d0cee1d14abf55f5aa8a1444afa5655833a027a410c8211185594e0f78208aca3213432e564fa7a60212b26c0330109592e0e782f0ac930bbc05196478fca20e252bc12514ad591615a87e528064fdc0049616a93710d4a4d56438c0e0d22b20c48f283158fe3f280a2ac7b0d84095563b803a01bab1cc52f039158de3e787ed013958d632186aeac671fbc4444a8f83722a3ab18c461014e545aae3c2b32b8d58be1c1875108e158b6ab88574ac57046c07c562190a65882b14c63904fe19744608854ac4f215c4755625807a175c21e56238a2e5342b10c89329a1587e41994d0ab8b1f5cae2561d8aea134c221549b8922526ab0dc2bd0145586615a826cac2f18e413f826eac2b0ad4b09c63904dd58460a59595028d583e12d8222ac1b003413753f7890a4fdab05c75f0b661522b04c3530e59209e413824eac0f0d0c16656058ac6157c38787450de1580e05b95c2ac031d3c204c4090f3557fe29481c92bfb101c0a555fb914a1daaafcc19903c5132e265864cabef06942d395acabeb20cc22955f3aab25684af8c7ef113957be0cc80a2abdb23343f654d189725342af5c23b0b9207eaaf4c5d727c9579e08a84e0a7cb18dc9f2550384aa540aaf2c5f70d0d578e3ed89baabc31f8c4dd55df806e020aaeec48110a5576e01995d5abaa26eaaecc361063d1fee3fd889cabaf10ec50b55d58fba1fd4ad455d3858e0b241a455d1898656020dfc4eb03c506f60de81bf069155662d3955897d70b745f555cf82fe573605f814aab9711c40a5875107055726291855cab8f066405455c591e21daa109c213005d570e0cf851d026d570631e826e80af015c02c8348aa1306dca8455bf8a2e067409b94a703c5546ea8d87e6ab7b007c11155bba89e208c12755b98c720a2c13993df010d56de0a380b3299312eca6455b5a7aa028aad9c4f90a02078aac7c4352b1d56c60cc809eab5f06942d595adab42078cad5c8190fd556a625f94c8ab4f048c1a455a580be0d22ad0c4832b41568e05b80d2ab43069404f559f880e0e0aacec09f27b2020aacdc4790eee13142b255998c864fce03f93f2ab2f15940a59595880e2212ac9c3610259564623e82a5008e0252ac7c6432a295636a52951e8fef1fdc3ef558b851e021207ec70b01f9562624181a90145561e03f80bf01e6083e107802eab0b03cc38b80f4ab071f9c3ed8084ab03191cabfc6450de155f607980f52af71c5ca1b55798e2a0c8a46bc0b702b2235aabbc2832a5318f40f79528aaeb541c378864708e155ce19f82d0aadf01f424c86c10c861794ab7557190fe2282a7cc64309221b04a7c40fd86c61cca07bc0fd002a03daab7c5df29f955b629886f0a9fb11e433987770ee2541ca7e86f0aad71f6c04448ef8fc21f643e787e511dd55a600480a0aacf00d40f7808927be22a2ab2c4af0b1a1372a3ac5e328e9558e226826e90a322d44285561a7be09baaafc4ab09b9557632186c10ced556e28b813aaab314442a155458a225512aabc87d2aab1f8c04155538e1e1e0aaa8c0090139553e2eb81ef0cc251f413743858ea60e12aa6c10f022600ba32ac7130be5194e260803b0caa194c2a388992a3d552e0f7826eaa931bac2f955478c061102aa2c5a30a854fce24a93f2aa87015401755418ebe1af432f553f856a54f43f380a0aa7b01d4a9dc63910fd4fd615a93f5283554d6a9a826eaa73224c2a155378ff6230aa9ac8351111) (ReplayFast.packedGroup 6 0x11e423586630ac9319e14b8084950f108cacf409ba3963da48c980ad08fe0154221843518ce11cc22690eb0906475c29185b7015e129c81c86b5006e46e404d855d0abe1d5c0a780830fc21f3c54391e10cde198c8f291a9059e11c42da827d29424fba543c297150d026e01b847f18ce11cc24191d70b6e129c35a8523284a1c3c2b1814f01061f843ef91dd107a2064b3d91e123ca0a5c2da842305e2026c0f355558e965a02953c87b1182196a676c5e50ce9338e0b68ccf8a8a3336aaa889c99971bac36b84ce98cf46a48e984b923ca16bc8c98f69015e46e481c803704fa319a65ec52f09aa32ee06284b298cf112c0b696bb01112f56a54808297a75aec0434bc780ba56925aed6df16b92f160c19662824f01b41b5812696c31e34343439f873e13fc27c8cf2834f0c241468b38819b069c5b080cd0eee1c3c3bd8705097e2f149458b5d0b6a10bc66f4bc5885e12fcb6f839f99be1414671439582e20594945438582be29420d3c0cd0eee069c1c28395073e16d48c8439f831216d48324395834e1dec3bb80cd070a1d5c0a795df0fc2219c1ca85b5232205fc8fa96df24fe0a4ca7183ae872b16d49454385834e2d8406687770e1e1dec3828395070a10bc5ae8bc4872b1c143bd870d0e1e1ddc0668b61034e0e541cf96df085e2f16679850319bd0f9e633850318a10e7e21796df15dd0e5608d83852dbe0e521c2c14f251647040c490a92bbe1f7c40c8b5d03d5069e5b080cd0e221ddc387870d0ef61c1465d84730abe148c29481a725164dcc2d6842f16ba0e120d3c7110e1e1c34b6b81a7073e5b7c2178cbc873f0e7c1cac42f070b337c21d8cee834f1c4438281a7070a10bc65f81dd2db50e161cf8395085e33441c2896117a6340c0e8856f254d069e388870d0db21f143d587c1178a0bdc1ca8353085e069c66a838517aa4efc0e88ced0ada4a9a0d3c7192cfa25848bc83e7081a103c6678ccb190a2f1c33f869703a2333495391f5045e23140d38850978b10bc661967d12c2103c6598bc5026607448fa56d7adae16d42d492a6adbf1074b6d56d78e1e1c1436c8b8916f64efc2748b80ab3f16d40f5430facd20c3a8bec383029532ee07b9191238210748be855f08f640dc0b58cbaa2fb03dc8c891c1083a14a48be8155197710bcb6f4b61819a1c443bb870f0ef61c142ac8b612dae32ec07b919123821074217959f2dbf5b645b5850316e9567e0b580af206d32ee2178ad716ba5b7cb6d4b5dab3e4a2a56bcb5d15ae032c65d56df82ce10745ae56d78e1e1c445b080cd0eee1decb6b4cbb819232ea56bcad71539545621a9514adaf1564b6b4a9986122a62b6bc0f72dae3d9c7ca80f7023a2a7c619841d2db15b7600a8788adb310bc54e56d781ee3d9cb6b928b2db25b6e20d927eadb35b6406580c9085e32eab6cc42f15ad5b5e0b38fd8ab3f108c9974ad795ae033c576554782a6577aa69c05b0926110a974c4912a8d2d863bd87050e1a1c3c3bb8711019a15645b092e91ffa5246252863296e32dac21d8b70a76b0d9c2165359821a50ba991c33f065e04b2974c7050ef61c3438787770e2203342ac8b6102520dac2ce8343020e03ec024825ea3c712742214b6180da2d84252863325552d86034806d23c62d84252863326f1478e97491e3015e42a2974c16b02aa059c057903729a6413a8f1c16502a64704a69922896c310742178b7509fe2daa56fd491029503363bb80cd20091cae00895bc819b0334b6b877b0eee1c44386870525d2478cacf8b612566046c9c0816b2db600dc04487e1107a4e7456f872b26452b7e0b5803701121f7c40c8adf03d51cae21a86b500c64acc2d5872b276a11cc24f852326b25064238841905e21a4c15e93baa5d31c143bd870d0eee1c44b6b92e92b3f02bc86952e9a7025b6c95992e9264702b48b552e9a70205c401d80890fc220f45b086b526b21064b6c82f096c318cc9dc4adb897e2a7a066c77b0eee4e04388870f25662b6c07b91e302ce033408e8a98819b1dec3bb938125661c3c3888adb01ee478c0b396d70e1a1b54802938101ee478c18492e90086088c01480cd0a52052cacf8146819b4c8c9c09253070e0dcc5b080cd15352b6e3bb92b32dae1dec9c087110e1e1c343828757029e1564b6f92e915b6478c0c4817f21a6494c01e96db01121f8443396dd15bf10649ac4adba7020c24959811d15b22b7c27d8adaadbf1ddcb6b877b0e221c34b6f56e18052088ab6fc017011e0abab6ec3af06e64c8ab6dc2770532005c97456d78ef61ddc388870f2dae4e0480280af21a65b6c0a7817101ee478ab6dd2b321a600dc04187e1107a09149c080ad26b245ac149841905d65b6615a932296bb2a745ae80cd16d55b5e3bb806d20095b5614c8088ada7062c07b56d18aa61c3c3bf56cf8b16103c3cf56cda23a175c8b156cb88f6063404a5641867a10c2075d42f2c821372070c0eb01c200bab64c1f508ce11b40218053005d5a1e1438293285a4bd268dd6871a3530ce25f91c0986330c46258c33071a30f2618d6c9186a0e5c61856c987220e84617562980f258a2a16c28b28594b2607692c88217042c083802ead0f0a5c8374a51a7ae1f942418a50a5a71774a8352c98e2e0c82837d06f265e0a64964506f85260a3c9694d1ba0de42a41469078961341dc2eb90ca960b)))) (q (q (ReplayFast.packedGroup 6 0x12c3f087df10ce20cc69e86c52d1a387471c82271cbe4ccc69d8ed91c923ae269dd68d1a7605f47758f10a6670954302862d1ddb173ca954eeb817e01040918eed01ea046425a81b51dd53c460be82f51e220d2432485fd013d3bb605f810d022a03d4a8b84b50a5e3baeaac8eea9a7b122c7208e231a7a3bb402080bf2dee110c734860b0c124ccc76f817d09ae3c42999ce491d853c4605f804105ea0be417b96a706920dec0a58b5b0a6614c418c86f089af043426b96fe9e1f05b472f968d1cd13bce03a8d791b1e21c4025826b1ce305b46ab4e4985264d926e3ce571b3b4e0c7284d3fa7063a5a52dc27d1c291fa6025805504d605b472f47cd82c25a74a5482fd05f2556a135c2fd05f600dc9ee409f94b61aa2007d36f1b8e003caef87e10f9e4ccc765400fa6de371c01b807505fa0bec0a796a51c4e34fc3e587cd0fb21fa40428d9d1c92003c0cc809f09063c3c73896b302d63c1c77084730b6e3c42007d6a51c4e3674724936f1b8e00dc03a82fd05f634fc3e587d9010a1f343f4800f029e545c287852f1e1e120c444826b014136769b7978d1b8d34fe0a7936f1b8e34fc17a804b1de6367424396f72c323c1cb75979b9c925e360a98e70add7110c020843500fe02fc2948789029600bc08a84072dfa08ec1138348ad4b4dbc6e381651ce13c4629485630efa3c42b0cc16d1ce13aae17e82f7006605cc06c426b84d63aaa9c0c03705fa0bdcb4f84c1270157a602496eaab1b00dcac6969e9e233c441458eaaa96f0bec17b803504154e0e17c82fb056a5a92999d38326663aaa9c1c27d1d554e060b994b70fb94df63fa8816a31b05fc8c6537785f60bdc01a8206a6cb0be417b816b26c94dbe0578d9ca6cb10641d4533385f20becb0c5303852257a2947c529030a15928a3c007102a1fcc06948ed88e616dc4764fdd9fba4df2856c4bf2c493f767ee90ad015a451a856d78d26663f74bcd90ad26064dbc01b80850fc21f6446687e526ca0154243968d28324e0c2fb8485057a4a3c35a86c727021a2a947c47326664ddc9475303a51e5e6c85693332f1a3f74b5987e10fb21f3c3f293652d1a4c0abc6d3332f365e348565409857a5022bcfc6d70e0e184c316579d86de1ccabcdc0af1fb94c0e9c193f7001222a49815799891e11c2bcbc4b92a895e5606f802eaf271534238579181fa18cabc7c5110a895e3613e9302af171f5c478876caf1311c4a40c437290152ee24594baaf0f1b0c33b559788f6062405f85292b2e596ab01c1512c055e163eb88f0af0705ec54755a382a2568abc0c7090e5d5dfe24193ee978b11ec5e253818c6e4e02b7ac1a50906169c28896f4aefb011404a5563856a558c2f45377890a0af40519365034a121c9bb977b8b6e129abaec4ab09b556b628895dc920f0694ad646b187ea1d041bb89070f1d1aae35884630d5551a6bae94692c115de623e8094aeef02fc0a25525886a017ca925775821a04aabb9c79f12c2100c1f046a78d461a9c238577180fe4a348fb837324e15dbe39e876ca9d301fc03d91eda9d247b2aecc71701da5762bb6c35b0e595dae1d3820506155da63f08084aecf1dac47b88e50e595d9620282caaec71bd4396424b8456092abb0c6ff29055d7e3139416aebb1be418554378e2250dabadc36908895d66382872eaeaf1cf4a6057558f4e1e4639d8790804b009400980fd282e088aba9c07b004a004c1578224aea3055c04e574f92c60ba44bc574da8064f5c138826d08a2003409d574b8eda5d2645288e2ab6b1214ada9528ace700dcb3994a52c492076042881d04155b8e28b96e32952021aba3c5650b9e12d421e57458e821e42ba1c717284928b65168136ae830d8c3859436ae7f0f542b24a6590ca1f7a516c44b013d25764ae8a650a7e28b2b9ec153033a24e2b9dc77d0cf128f6145808892bb257429d853d147925764a3853912b9220643b8880ae7315ac2b78970ae6f10d421b9358ae6b121ca9d45f58e1217d2b7ad6f50ae95cce3f788a6addf145c1b996ef100e5a3ab98c3cd085d591e051964705e15cbe0b68086ae5b0bbc1aa82f0ae570634b88572983060252b93c1ef11515c9601a958aae471dec37857218f165c7e29184892e355c7602d802eae3716dc2cd571983de09cab8bd64705dd5c460239710ae2b206c0f5571388d21aca0dbc1b7017e572ab88c2a101295bc620d96f0ad1f18f4b47570f86d6097ab86c4d30ae95c2e1a1825eae1304740f14a578086295ab83c63d03de0a0c34596f904dd5c1603b863d2a315c0e08d81eaae0311a401741a1809a068404f56ffab0a131c07a549f8022527ab7ec01f0bde5062b7dc68b2df320d446756f7890e2932b7ac8a70fde027ab79d407010d5bc63b183aeaddf0dcc0b1813a813b06740f38815102620043f280a3013a112c0038136addb05bca4a56eb862a0872b74c17d151d5b9e12881f504395b9605e812301f15b8e0b08136adbf4ffc04345e9856a02822f0c5e90bc21bc2b32c4592cc95b6e3b3863714095b5e1169438acc70f3c3c2561d8932016c304941895bf01fc299837f15bd5696253858325d10c5e13e808483ef088400b81f7062e1bc2402c0770c720a241b9845310aa20143e7813b001a5a82acfc51702ae04daa50c16f0b4e14444ed53ef8a22221c3f285a72b420694025961ca3bb) (ReplayFast.packedGroup 6 0x5f454787d90fbe3b0441985110b4e15143ab86750cf61b0c31a95dd1d955dce299956caed738c43e68e9a9dbf39043e68f029d033a042f28ede9c8338bc2f28e409a77173c7598ec31a76179473e5763806e0c5c74d96b31ca13b6676c8e909c4f0bf417c82fb006e01cc13e83172eaa1f843ec863d0f9e1f2c713826d00960acc9e54e199c324e0475e4e359c6a1f3475e575585f20bec01b827d27060c5aba2c4592e7711ac33d43ab8cea1d5c17c82fb05ee00dc23c86770c6a5cec04287e10f9e219c1398e911d2a0eac757573bae760a4c13e8e94ae773acc1438e90836f01f48c6817f036d529601b94a51db55cae1498e4914ca0212b8dc4b90a915bfe00c802d04395bbe17e82f9006e054c5ea8134add702fc0a656e788aa118c33d56e580b6124ca0c4e1f82da059470f4e279e0e4e0471356e38e4e04541a456db8daa1b942f856a787ba04fc1f2462b8e4a18aa1d6c41d07595a960b5816d1db55a4e71687cd1cc95a2e0b681531c75544e2409512ad0f1c342f84f039d0e1794781565f821204aab19c5cf0eae19d226bc315002d044608884d6ac3f0a7cb6d55a5890e5692b0cc4832c65561e0249586aa9f0a14aa755bf82ae56fa9fac27f27e9546603b9518abdf45e4bb955b5858256d2aeac27b2ddd56e60b096e2ab5300ecad4556784fa559a329c4510ca5242635c8908a8d30d4ca34558b8df65daaaadc5232e3525760a7895c804b5034012552b8f6a5d8a686c29f1a19547e1c59686a85b0a5ca1654a980825a9a57dc33915f5506e13f941aa7bb00eca8f4eeb8b963baa9b2c0412dc94cce02196e687df0fbcbaa52c987ea5d1275cc10d2d2537fe1fa968a9a7f11ecb2f4d3d88f65caa4b5c3612591207608694988bbf19242ef47e98e4e25aa312c7070c49003e0078dfe840f118c33c40998132359c69f8d6a813302641038d3f1d85081e7518099813200dc17d82f7266611e43be881d1a7a09dc15180850fc2207c46687cf0fd25a3400784851d2e3a4473c82bd0d8e081c33982450c6a18b42fb868b0d763aba74bc2f905f63a0e31e82729a7b207404c93330efa34de3638674903b173c2f2881d1cfa34fc73c481d91f23a4401b82fb05ee0a0c40e48f9806e34f2192c4792e75026604c8d3f1ace026469f83251d450266a5487e908f234dc04c80371c6a3a4403f8529050e563c9b24325a9521fa402a8325104f121c6e384428fd33ae469f8e96864b52a423c8d370c9e1fa401b808105524f747418325010a34ec3f085cf0f9e557400793df1ca10c9601b80850fc2219c40f83250d9e0ca436582f905f60bdc0b58e4907620ea473e841d040e209c3b44829905223e21d5c41b075552a669b87e9006e529675e8293010a1f844338e491cc94f7e31e8ed8a7bb0a1c14c8e78a7074f7c1394e399c7201ba741c0371cf23a0c143968d26cb021400787e10c7a1f3c76c4d3b806e0a6469d80849db30be417d828704e534de74a87e91db6026471b852900fe11e417c82fb1db2563c00784850c7a0b0413a87cf0fda35cc69b817f2bde545a135c1090391026617e82f926de02640ce95df295204d204cc07505fa0be417d826b2bbe1f843ec87cf27ae04d409d809926c94dbe0a9815f1cb94d9622882751ca14cce3f48ebd1a7e3a6a725c7570ac938e60e386329a7f00dc9c193df062d34de69b87e91a7e3af473289bb0fc21f3c9c18e9a9a7f00dc17e8d3f1c72395a69fc0371a7e562c3f087dd0f9e1fd49c18e4a9e23108c1784e4b9ca200dc17e81652b5134fe01b82fd1a7e38e60b295d49a7f015424384431c9a371c7344d378fd2387c6a48d3f1c2234dc70e8055090e110c6e38e229c4b0ffc1694dc78086096c2f286c72cf601bc31985b7277e0dbc36c87329b3b1df49474d379c4a34dc01b82f905f602143f087cf2d4238526cbc6b90d1534fe7118e150506352401b80850fc21f3cabb800f2d1a387269ed58b051e34ee3f0881f296d34de1458e148fd31fa443e87e32d6621ec3e78d9d0fd221f43f196b31cad31fe28885748fd31f3463f8e2d1a7a365c63f804100ea39a472f87e9044e121cb7b84430c0e34dcaef87e10f9e371a69bcd37017e14d417a814f02ee135c72e834906f6052c297853109b931fe738845102da5acc3ef88330fc2233469e87cd1a76003c2428c7f1c725bdc25c85b10bee152471a82bd0d221a2c3d18e4a98ff5acc3f087cf18fe34fc75c4c7f9b2e02fc03f8e710a22143c03a816d04d6012cb5987df10321f643f28d3d008234ec0078037010210d424396f7088600bc39296fd0b9208ec1138c7f1e22545c0be81fb055e096c03780e51dda005a788c48505ea066408a80a306920af40dd8ec09e1f096c0fd4ef383320532775c7510c9931feb7b804b00fe010405f8435005e08ec2e484872dfa025c17b967b0b420b3c0fd825b00de046c0f181990132545c07280e7097231fa738c16d1c53587cb594d97a70234f470e8055090e50642fb8d3b001e121470796b302da1f843ef88cd106653442288e19057a1a2c35d8e289a7b01d46bc8d8f1ce21f346a793811a92121c25c82f905f609acaef804b0fbe110c41997971b0e355c2d885491a7a59ec6cb95b91acd34f629785852a2e368c0be87631ae534ee03a8ef31e1e34eca5295de9a771f349c0848b0a6a00dc787826b2bbe)) (q (ReplayFast.packedGroup 6 0x23043304e0d833e14742ba4a27a9421d9c5134df7909a20ea6f9c41902aa0dcc178974d10711f4642d87d09bcf05a46f34def8f1a33fa6f5c0bf02fa341a6f3c4c12ab137860c185290291377628885a72c590bd603b82f49bb30ca4a3e93029bab14bcb754dd1862a04aa6e7c5d7052219726c3d60508e1359e0c281489a8b0adc3454d3b880210a269cc17b2eed30be0b785a729422254a4a4b3982d6079a532c5292b9d296e2d987fd883a079a10dc7fd043605940b991f084371ff4a2691768427086c10948f985fe0c0c11248a5832e5bac0ca483783724f2c00e814c8f9b116423586788f971c94393805b08911da623c867523ba19ea365c6cb02ee05cc8c446cba50a05c48c543d7a51a05dc95143c58956131a1d8c5170a223dea1d6d29f02e6463a1d5c72508910ca60f795c0864f11e4aba42fb82da5562103c455040d0bd628e8852858b144431e95dc84db14740cf813883970bfc18083e282830c14180814a827b043c0848d068133496c0b091e6801f04f40a08277013200dc04287e10f9e377474b8df7001e3514b468dea827b050413b8037010a1f8443382c5015a0eb417c82c505ea5d54228814104ee00dc04287d927ae0bf403982fb0f96012c24687e10f9e09b415980a9033204f405681cb1a9e06140e5877d05ea0b14baa863508f214a46178563094a19ca162c03705f6050413b80850fc2219c3e781cb0a6a02643678329064e1b2c17c82f70c9e0ec4748826d1d2e3acc1628837114a0eac72b43b18f9e207c23c827705f20bec151877d1d2239f41398e97296e18d476585cf0d8619ca1d5c16b07620ea420e87688397072c01b814104ee02143f08867075602b41d6cd731c92355a1d5c1cb006e01cc17d82fd028209dc04287d90f96012c3ef88190fc21f3c40f848d05f20a8cbd087cd05ea09b415980ad015206646ab83ab0372353a1d5c16d1abe361c9bb85a705ba079a17ac0ad1acd072e01b814104ee02143f0886701320be417b83d703960f1475983b10ec63b420e5c8670f9e09dc3678329064e1b2c17c82fb05ee193c76d8e6502d63a6c1d883a927be09b420e82c50ed2229441b4141813205046f082fd05ee00dc6ea81cb1bce0bd46f784790efa0eac6e881532dde020c0cf87d90fba37cc9eb87f50b6e148c70a80d90ac6062c6e743ab813205046ea8de10396379c17a8def0efa30bcbc642f5813205046f08dd50396379c17b87cd270205b46e88dcf02fa0bd4bd28b39062a376447c85cf2f190bd613e8ddc839700dcb9541b7811229941d4414185f20bdc01b8141039606dc17a80830fc2219c1d585cf11f23a0217ac5cf11f20bd472685e51cd10bd62e788f902d63a020dbc1cb075a050423a848d00fa0be417b8037036e020c3f0886705ea0eae1498e490752106c73b42f5806e020c3ec93d705fa0bd417c8d3914b619ec3b88777290211c42878529027638da0dbc141075a10bc0e58475091a4dbc1d58e2d1cba39dc294829302e2106c4d681b71c1d0eae0a0936f029e0eb41d5842f0d86072c23a848d00fa05ac0b28e371c36296c7ee8ee10a522a3c33d842308e23b748bc878d1451072e0a080371d66395c0b581cb01050eb60a08037294a0eb41e280830fba21dc776803701061f8443382f91a76397414996f11ced34ee01b80830fbe20cc3f0886708ea392452d867b0eae3f742d9971a94b718d4baa8e94878b05dcb528e5c875b0504a528eb31cae05dcb5981cb8fc21f3c43381cb1a7611d417c82f70cf61d5c1d68ed0839718d476c414188ea00dc1e285cf02821df452d88f9185e072c2f28e0d01061f643ee93d710ee10f47208e691c2b12d417e82f92b8604ec28785650aba062c2db84bf1c4138366178e0d2eaa18d431e83250d865e6a706ce3102a639420e5c0371c9a38bc0a996ef0106067c3ee8e8910ee16dc29181cb087930be2e788f90efa11d401b928f096a10f443e87e3062e39e42f28ea294b702b46b54141878a173c1eb88f91dbe0f142e783d711f211d4246807d05f200dcbb187dd0fbe21dc419843d096a296c7819381185e1794706817d1c2a389c13e9755028204fc31a89a908e13836bd48e22985f4e041e285cf11f211d47268e1102fa2a3c74485110b4e15143ab8e7904fa5d545a08635094a19e252dc3c50b9e00dc1eb88f92ec61f7443b843d096a01cc17d82fd0fb21f2c2468e1f1cca4e04bc343d79cae3af471a8e1902da5acc0be87df151e20ccbcb8ec0878b3b0c1e2877d2f190f16761847505f20bdcbd183d72d265a2c71d87cd270238bc70683152ed609f4baa8b39185e18d41e2867a87af5e8c761848d05fa0bec01b80732ec61f843ec87df0f9e1f2c4198f0727025e1cbc682f905ee3a841e2817d07ae296c6174ea18eae5e9413e8eaf1c2a51fc5478ea0af0f012c0a7816d1c9a383c05f8049062a2a3c68380fb2822110c72f4e3b806e5a2c04187d927ae0bf417c8e3b02761144baa976a9e0f11d417d8e9b04fa5d5445486352f0e3c1a743c0bf02fa5e9a70fc14f02da387c74397a9817e5e9e024831501f55e8e76182f905ee0a3cbc697a12f4605b4bd283c507ae30babd2c2f905ee2ce41df8b3aaf4702b46ab57a1815a3602bc6c4750cea19ec36386352eaa3a8a761ce572f1a1df433a86c71d855e3623a80731d7a38d470c96b302da) (q (ReplayFast.packedGroup 6 0x4b40795827854e5de2c12c5290281608e07a836101f50c9e2f18326a3f7054c8fd58218fb25acabe7c81303c55c169eb82892f9e5c12759c0bf06fe3acabfdc16f2ff5607e3ab8a38b03b0a7cb27581baabe1592c0cc5c70c1d605e3ef88330b621522c0ad3ff0a91603e3ec980e9d2b3a5478e581386e22292969c5e325a560462308564b01f0a2c042580d805a3bac238580b837202a2bf2d7e50fb957863af85b30a92578444e58098f9e584ac03c4792fb560161b8814ca9d7067ca75580383723752c00c0bf1d65539e28b815729cd5ffe1429088affb05d4bfdc7670a915fe63a5864cafef1c4419157f58db24efabf9d5812f795ed601997b4afdf5fbcb0157e7afce1f7ab6ac0352da95fc645c865cafdf383440488a6adf7546444943298c7a5bec19449b3934e080c4d957ed8dce1e02bf5c10d09c15fa60f78e82ad430a24b504807900e04d2bf3c8332d5936e66dc8db706915a1e21c845708d219e4b438676afcb21dc21e57e3a14e055483157e182a648fabefc1092af95f762aa80f8afa31dc43bb86672f114b46be892bb050e4b42737ce6d1cde0d22bedc77d2ca55c8e2c284dca8931dd4b914e2f830a38ba36ec6dd28915f2636b864ca27f5f24885816b227d5f6626180c101e95226a44816d02a63de209cc135027200342288272afaf16d40f3559fac72052a8c8c4bf097247421cac395232205ac8e049fb833a27ecacf57d5afaa05ac0bb92a0afab4a2c0b6936aafa70ee40a657d185060a6497f48d186860cc4095423da2be5a348a54239847208f41a446418c822342be7c3732f955f363828782af97112c226813b8276003413957c982da05dc88357c786e23752be2c76328fd5f0e2358564ae5718f4b9557c18ec61522a7ac5b729e95efe1df80faa6370a0c98d57bd8efa11e433d46e18dc2131aa44d4891f1d5ac6242851d03525ac23b4c77d0ed15eee1b7812aaf7303f4399870704455ede20186ae880f101c0e457b582ca0222bd9c17d2a2d5ec639287210c615ebe0cc817d2f5b143ca8b572b806e5caabd5c2ff06060872bd4d68d22315e9e0b681651ec15e960b5816d1fa55e8e31c8fbcaf43111439987090ac95e6e8c68a652b2a2082aa5c2ff2a955dee244977aad430dccb50800d02695e3e3d09468ac9f1d84b27487d90fa1972bc6c60325d23424354809f09ba1b9c3ce57878906214abb5c75f2c9d114e22997639066151a223c055088d36566ca8d910691196e31b86b70cb55d5639186aa87b70bfc18083daae7f12e48e2544da89a57a20b8c76102e22812b27c6b723152346468888290fb00dcb27453780e621ec439887d1182214c3f186610a6e0222b95c485058223be4778084ae535dcc0a656ef810a1f843ec87cf0fca55a4b09561f82ee587ab75c16d29cd5a960a99693833e389aa73c75f29cd3bb6acb819f1dd95a2e38d871d0d0d594e29481850ac5590e7b484c11fe137ae18a8dea904305fc41055c988e616dcae4562dad1a4b2a0dfc4e5037d58ae0a981e2ac0f169cbc748378a5e20daaeec17f151d573e0b9875f14095426a849486ab9b1f844668d4497ab054c5ea9596ab87230c3f19724ab83108c0f54f118b5a108c0f4463b8d7a3c4228dc63b0a36214aad6c5290299565e0a995c2a80f501c63355758a3e5e2aaa7c5f70d15552e1af8348a8530a74a1452bd851e09f495e42f589020bd2a9cc0c1098d548646093e4a9e30dccb4754db89a6167aa5bc2b70c7a07bca9a487f90fe231a47fc07911fd22b63b381630a89176e45685daa94f0ffc16654a58c6e56b2a50c7671c9151f625593bf01e54dbe0aa936f294e3a82783c6b91e0d51862d394a102de51823e4c6bd0ec21f22a25c8a928963c1aa26c0291a0d503e25f95a29c37047470d53e388061e7a9efc86907654e063a88386a6ef05549b7c37304d94a163f480fb01ea0d84a07525b8c7209fc32f42c580f20b128f8c4191e0d37ce15b8df2a3cf091411151dd86e20eba8c5c6370cbd462614a876702de54828bcc7950ea945de111802901f53c1e15b827b05e13c0e0bd95cc91d322d44744eed83c602ccb1548058a3a2012770ce7710f50c4e2eb8e7680ef01dc7704125824a0c4a770c51d2ae2383276fc8332c450f4e1e982229dbb0cfcb034edba806585a76cc5d724bd3b4631c954e9d970e84a344ec385fe0c0c1114ec18006567a75ec2ff06061b6c37685eb0445095e0208123017a03d2128c25704a20d22759c17d02952fee17182d917f50c4e1898d069d5f0a54a6d4ea3824602f408c4ea1833e1f2a74dc18b0abd1db6435865f11ee1db274bc639050a552a74ad50923193a4628b816310093a26113964328313a0620282cc9be709ec6f94d458c7a351270cc04304ae386273ec029043939e618a96d28f970554a4a449389261f2a73bc291118218e472b8e5c9cd30a54a784e5d84fe4f8a72bc7cf103e594c16f954a9c6b145c71a4e4983d622542a44e41856e1a3271dd4d502f611ec2948d3f2e7e565a71bc225060e036271ac1570a8538be08480c30f1138b623d97289c2b0a4431c8e149c4f108c2d681e69c47095430286309c4314442d38169098254e210fc253043d385670a8dce9c3f060c410c5290ac9082601e85d7260620841044e1b82ce07aa70cc3130439376615b827f1bb13856a3e954a9c1f) (ReplayFast.packedGroup 6 0x605cb595141a50e45047eac0af1fa945069b890a52a3a45048df9225033a054caef87d926be1f947ea968d26ea4cacb0dc4852c3554760568fd4a9bf537c3f551bfa6be56540c1817f237e11cc03f84350a52121c23890a5029e18d424384731faa12fcb7b85f72e7e129c05686b50d26577c8a0932b26ea1f8424282bd2a395cfe2438055088615642aa8fdd26e221c413384a5085e3392acac5292e7e56540a5573f890e5bbc00e80c509ba110aacac4872dde5c5c2399594ae13007402d9708ae2f5bbca698443003a5c262038788ab2b14a4aaf87e90aca56543c456ef80ba030c22181150f115ad62208d092abd34662398435090e1d14b3d87809a2f1614aaf4d1395f2142c6894ce7867e0b2a672cd1719ca339c3de8d1899cb1e8c3d88ce49a2f345467087a71a2d4af614b92bcad5312fcb9f569b81fa03cab43c29725d90f4e1e98220881b1a74206879aabef0d3c8be489991325892af9cd33284634d66998d34aab757cca118d332ab557ce3d487b10f46340269ac7bd1a6934ce3e187ad1a65556e3d487a119f934ce3dc8d32aaaf1e843d58cf4a5cb0cec37784dca5c300dcbf28088a58f00dcaab843ca5775c5c050525f8b565c2288ec1692bed200eb018151016e200c3fa95a8889b1134c404fa7ad3e05ccbf3444d806e3e9c970986f223a497c0d292c7257611343f396b501454b8e294817f0abd4b76350823f30314b5e17d816d2be6227400087e32cb13ace2998eb2a5771f6c18b92baa0ef5efc9474fa7a58e62047d3907725c61134056911d31064aec968c297056a5bba8fec6c32cf141de83b986f223941de96892e50d86122483b91fd30f61f649eb87e5089a497c4fd986d25b94b4683b91fd30f61f643f28fa7089a02b488e925f258e0674b0d519782d2001ca645077a0ee465c96e5077b0fe41dc244986f223a4aec96b852f2d365e0caad92d115ea053401595992e564b928cbd6a9232e61fc83b803330de447495d92d70a5e5a6c29a979925ca190c36193f300565a1c0a3814d0782065abccc44d0c7a0b04477827d258d5e0eb4d85b72fb55a564529694a5af14bc03f987b0fb21f940cc81b925ae4472b54c52f00fe61ec3ec87e52d525ba4bd9911d2576066496b56a98a5e01fcc3d87d90fca4aecbc1911d25ae0664b2d96a920ed4b5e226969b01460b0496b958f25c95aa69689783223a4aecc3d87e10f9e37541b897990c6a190cb548270af074aecc3d87e10f9e5e0cc01907706e24b44bcc86350c8609c497282b7258d5e66b4d92d70a5e01fc21a9798b10b4f5413a587bb0f6620e01b9880b0f761ecc40d87f20ed5f4603d8d3f03125f42c3fc0af1f4d61f63f293f6b0f70214041814f30f64b74b2c925eb0f75a6c29185b70ac61df49685879856e09f4404842329d961de41e82f0b0eb16dc74d585582762222b75c6370d7239a2a3cc7090e614b9e14b972f0fc21f7c46088332a821144b75444da58e497c226969b30de447424192e1090a4b9497392d7086a11fc21180b100aa110cc2a92e30c861b0c9f984a723fa15f42c28583033a563c357947912d96156c37911d24be113483b92e7052e00dc63387e1107a5ad431d444da4be5a6cc37911d090a4b94963985525ba120c97092e725ae10d422685b308464aec15a987325c6190c9f9975123f961ce13f82b52a8261c66fb863ab0ab01ecc37911d25ae10d424292e509064b8423f969b0b6e6154b3b84a725ce4b8c34a92bb0d6a556c92f92c70332108caa8586f815a3e9ac36c5b72cf161ae2db85230efa062c2b157d1afa2158ac34c1812e21218e1b9974d10c60ea2bdfc18b017e5efc53254b784f252dac33c3690e0e1cca765c7b91d9561961b39774a2fb0c2cb34824c8dc3186c397830d0dae0cc43074207840e1aba128c4c9017e049403f86d330ca5054021950f0dc203b4091834904a207d4111802f0e265202370c4c9017e5054ac28deb098e12b48be46d38da61b82c32c6ef0db6131ac31c049062a0892c30c6450b99617e145972a875b617c1d69062b0bf617c85e8165239d617e0b4816d206956f602195bd00dd61763a083768b0f161c2bf8470ab8316ccae0585b8e121cca404c27d2e5d04ee40488350275614e20183fd0ea9022e19c832d30a6022c2f28264a99f01f424c94cf2795616636d86ef05fe0c1426380fab0af0014454408b86060bfc152959101160892c2ac6432ced614e18182ff008e0a9410e585184fa5caac27c33705956136762827d1d495c7603e8303060a10d4b8e584b8c8611e4b3b584986060bfc2f2960eb08f0ad47535845b08a39fc1418e92b08b0a3c13e8e7a9b5b36a40ce8dacb08709fc6dc58419b8a09f4753583db07a0adc15e8ddeb07f0a8c1ee583d9c020ad475654ff85461794a7f583b84b617aa70ac2b51c2960e633885f2b06f10644d64b15811e2c52c18c1812c712bbe57781d5039a2dba577caef03a22a722a3c4510a8d36fe03d8dbe9e1b0c0418295ac9c8b0c041828e4530623c326dfc03f2a85072e0c581ca9b5b066418083051b5236b40d2814d0a5e36fab1cc33706760c0418281452c720502c1ac2872e5538f618083051c7a60c478041cb8efa072a76fcedf0fbd550e1818305086a550ac19c43506060c140209542b06314bc0a6582f85823a4ac16c185304960ae37f976eb053))))) (q (q (q (ReplayFast.packedGroup 6 0x44be33c87cd2cd942462008144896712cc3aa86f09a571c8c201954a97071eac3db8d2a97030ffc392823f2a9505160a281c08adf065cad6818e828b567c0a2456d8a7e14f4517456b8ad615b45c08571171915b62b7856d170515ae58f8b1d0ad62c9a7e0cb41169214e459f423581d25e52118c2350461049e1b5812700da5c2a1fcc74110b2515491482b707f129460ce8a512f9d3c3e34e82cc98bb3f0462e80af2121317662e93291f824c9c02a848724ea110cb59816d09a61f743ef888d103220cc25c85b10a923c3c08d81eb0a1a1ee47ee4f0f98ba4ca47e092752d661f7c419816d264e534428b92112dee4cb430385ff0972009c0408f0f235a13240cb811d153d3c3e02a8435008202fc0378f0f005d317662e9091015e3f0262ecc5d1f813ade0d295af228e497a62ec0ad264e49d48978eb71faa121c62e83952bce1f64aa389bb2422556c8d64eb7804e11cc75b8eb50a4616dc24493272dee3b5c02a84432ef617dc34986350b8e135435a93311d0612140a795df0fc2233434582c125d55686c0f95c8ab0700dcac195a0abfb027cb3e55e7a7ae1f940138475034a120cad080a3000e4c9cacb92110a52563c97582c1266131767ea95e72652317499655fb8a523b5a62ed275004e3f5424380550886134cb7b85f72d1a4cc47ee84810d6e18dc3c685ad00ee1a1c90888c718ba1f6c4dd91acabcf00dc03992752cb24cb43ec968d294a4cc2acac72f281a1c143395557834a586a118c231005d538e2e2802ea7fb579c3f484db095e05329adc74b0f314d560c58768a69f0c549994baf8bae2eba9a3c07d09324ff299fc45b2cc1043e4b0840f03860724a79810f02954be61b497a091c71be4b0495fb11c5491692281a521f54a0e2e281faa43f1614af351f5872a538c8fa4ed99db24aaa5f1c6d50dca17ca5dfcbe1177e1a0c5f151bb8dd61b5c263513d8212427e2c581c49daf10d476b4fcf834a06749214ed7890e11c208bc7e9005e10fc08b84e09da7080c2264a69830e29a2631c33d065e097a041cfcf015e020a09dc13b113921b6297965b1e0606ecc34962e810757f404147718ee2198c3bb9788810702c4436934f09123b4c9a384730b6e129c04191bb0082148c63195c90ac6039c99f935500aa5bdc30e806e98c721b49a78ed3268e11cc2db852318c53b4e99f909f2aae21b49a78489010646ec7698ed72bfa44f4aca87df10663f3c02a96f708864d54941860309b23a24a68935b0a1e145c90f81bb2f664be4c1a8fdcabfb02b47e755cb8a5e3754bd993bcab2b427caef955782da4a0a9f7c48302da4fba436c86d268e4a0c25c8fcf015a02bc89e92d7213d21b6941886d2aae4d6aaadd18d14ca05fcb778406aaaf4cfcaab9354aa67054ca995557ad1a3f3a659c8872e1921b64368cb3213d54ce52887d92a8d21b64368083237615a499f867f18ba487caa387d92a660bd262ec48708e610d4532852902fe5bbc23897172b2a5c243a8981b28321df462e5535833e054ca329546aa6718f497c5433834a497aa15c489094d508e387942482b702dc0ad80d28107020c659c0af1f9d31ae0c08fdc975f0a749704083a13e3f3c94180ad227a00ec0b280830fb21f94aed9355267e001cb46935b090a2ebc0504c6390da4d5499f94bb086a121cb7b874508e259ec62ec5c70c992ece08e95a2975f0b0497c4a6988fa0a9cbbe4a5584063b2a521c40103910e9e1d383991965274e24684a6930b26145348a430ae225ca4c2d73914aa15b44c249b5a86650aa4cdc9b513a6262c16d899a93a70b9416b89d2936b26d44c382df13492eb65d68c5d175e15c46354bad98c62eb42b58bb298c715b42b78c629a670e3c1d1839d197133fe9bf94231a6633faa95c331068604b2a8fc05500dd50a62eb844ca37b05b40b291bca6e7547c9b9537f8f16556a9bcc7ad2aad4dae1cb982aa6c31b14a99532f852e50a2484c48512114c0613c9726a51702fcafe522987ea61728e0c04330913a8e0288ea2a28b1c241e250a986b654aa68bc1151a2d23b629188eca0df01fcae54fd980f254d20fbcec303ed3a0e235960498671d2c2384b5d8b622f4a4fdc2cb174d0e567ec8395015a45121cacfd926c24de405790a9006e5bdc301937f086a4a2c9978485057a0e5422c847326d612e4b5992d70fc21f643ee8fd50f9e1f949eb87f5014627ec0cc9229260201049b98e82872b2d7499793611fb25bdc9bc860326fe0af405790a9006e121c02a8443094e0e549b996f70c064dfc24280af215210d494580850fc21f643ee87cf0fca1fd40518199034a06747ea92290b6e15f47419300872b3f6405790a9251601040218069238230cc1ca82b120de047454a8abf0aaa065a5aed28b26f23f742da8b5d085e4d847ec96f7265e180c9bf82bd012e12941678c90ace302fcafe8250ab6f518caef5301a1525f549b5928b2382065cadb4e8380fe015405f8dd5005e0dc40f68e8326014fbe9f796f50fb259c2a8ec2b511dd4dd613c8e569d1301547445373a85a4c0413e932ea6e309f47d8536780020014ab143278bba0c9a8a0c09f05954296354809f29e53f568a08fd521494cae2118fdca50f5054aa95141a50e4cac8a091bf26cd4d7e31b96c0a6574dc48a0936726be121c7ee85b90ebe59ec9b9522588c619ca8dfc4b902da) (ReplayFast.packedGroup 6 0xf1c1e483b507960e2c1b086810d062d245a3843108062d2c3d083f901051a0e1ff84308d035c4c07e842f078e0f2c3408c7509fe3162340c68101fa10bc1e38683094a31ca341c4ff2e2603f421783c7076a0e2c1b08be918ae30dc1ad873d0dca316c3d086830a6a1e3c42d8901259215a42dc46e5ae2610bc1da83c7186e0be407e8c570e320e2c1b08d2b0e8e51cc1148c4f17560fcc1bc81050fa11a0eb89842f076a0f1c61b873d01fa315c37a838b06c25b045c088f08d035c4c07e842f078e0ed41c583610dee2e143408be918ae30dc85486f50f6a5d24b60468186c210bc1c583b5078e03f4b8986f7170a517437e80fd085e0f1c1da838b0dca30ec63b87a307ea2c14341868116691b963da86e511ee23c4472885928aa42a45f88be50e762e0c1bc8b9c8def1ad4b8980fd085e0f1c1da83cb17de31d462c8c3d06b61bdc5d68c790f521d04470872c975b10bc1e59713078e316407e8c750e8e13a46304b858a7e2fa462b8c3721521cf44708b8190b21e3e1bc947317551d0642c9455085e0f2c1c583f50e820de46ff92c90f1e04c42b49329177e2f845c0868117b92e0e6ff92c9026215a499446e58dfa1b924dad73713692df694e8b7d051e09f495c4b7da5860a0c9774b4394d217ca584c56928422eb24dac43908ae44bc2f9499bab3e02c2103c643040d086e10d89b5209240c40a8905e807f5c4c01f45398fca1fc204cc75f0b6631a2033c63930e500fe21783c7079258f4074959f00ce58f42178315013200fc1e383c907960d84b36853913362d0c86590cf213211343af829118dd14e601f8099085e58f418a83612cda019c584853916860f1c1e483cb0e1614ea29cc03f085e58f418a809916120d84b368067078e0f241e59079168614ec100853896871294bc84067968610bcb1e831501be0264033803f078e0f241da8b83015a4244bbb80af16f92e0e04c8067170602ac7954b83968610bcb1e831501be0264033803f078e0f241da90912eee56b45bed07320be4064824819d16fa2ec25a1d63d01d210bc18a809900ce00fc1e383c92b3e42fc2eb9072936b26d4a339026936b05a40ab90248e1726d41488c168dcb5b04b44873b187d02661b0812b170a1c2c033803f085e0f1c1e483b507960e2c1b0966d01321b945a192ab02da4e9a372c62f0c662e04a2e84a50a7610c49a192a108020fe40a99777247902662178315170a1c2c033803f078e0f241da83cb06c2306460d86e50c665174252843108025ddc5c185d723f602625c1cc3918da31945c18bb102664902372c42f0632037c074808107920ed41b082ff1e0a516c03f977718a63fb420086e4983714ec0b68037010a1f7443b84a50c66113476c96250a7e31ba60ccb4709fe2cfa5c2c03f085e58f418a80810b911fde01987f68e171c2c1b0873296fb42fc1429084966b30a45c08c709337342c5be453b9f8214ec4cd8c688a7714fc29e8c508a7314ec5c2853d0a722cba29dcc19183614ec59a4c53b0023accab64c1784fe41aa5c2cc171661266e29d8c5880e3266c038446f88de5c023b4c46d08ce00ba11ac633279e18a2033c361046a564cb1e842f06321ccc033806d292112ce3d08b0480cf0d849148235085e0f241e580670b6e11cc9df84af3035019e1b0806708930d04218406780ce100c5c24067885e0d8403383190255019e21783cb079208d4b89820f2b26348491385a1007e0f1c1da836102360bfc259843900ce0c840748a651a7e1ccc3b4852300c611222e4d2bd1369112621c802f0b921124859844d18a6492c9d895352555314e99785d718a631b42748c5e8ed311cc23846e588720bfcaa5950f03f200ba107c45d0ed1019e37284390dd6010c0fb820f00ce1da623685648967541c259456b98c610c211ac42f07920f2cb898560841f115c22e80678086019c107403f885e0f1c1e4803f2e261da201fc42f07920f1cac9803f0ad608d201fc03f2ef115ae21783cb076a0f241e39745029210045c242359a6e10bc1e583c72e1a34acb8582ff06c25b9cba295932e2e018c1e583c70cea53bc91c970907920d8436184750d8e19ec32298192dee08d4bba856b271d34de21783cb078e34dca2d4235862a07ec11a571788025b8c2ca81c4ae1710bc1e583c7094a19d2a2dd45b2e1641340b691f2ae270d84076812aae175c2ca2d570d86c25902b85c15702c2418a94ed09520e609e4842523988ba11bc33d50bba53a42ec0a99238ae13115c234867aa9df5b9c996973b0b351fde0b9969f0fee036a5c7c31704fa53ba5c2c36108612df65c78b7d0a722e121bcc3f306f15b061cd976eacfb117cb89566d80da04b259dc2df16890fe65a48b3f16962cec59b8b4716521bf43d083f911c25db2b30c35b04560932b2dc7b70f4a2e625a1cb4308762cfab17c395213609ec8455605834a5542af3c47d0ce5348622a98109a1f1174236855e9a17342c29d853d1a1d342e685853f1a4156b61b080af0259567e23b8094a66300247ec4c17982e14fc60d532d88aa11642cd532988020712975d2eb12b12e6e3d58b9a971b2e245c587a117194c9e8a387b50f422e52975c94709f6253a93ac45708ce157a914c0df0255489e22d97c2a4234844bf1904ca4234844913816b23e548460af8153251146b62f28632a28f2e4c5cb87a91735)) (q (ReplayFast.packedGroup 6 0xcdc19d8339065a39bc1798f13040e1ad4b8e80311e2a108c04287e1107a0bc415b8ea68d03169c63f45ed88ca081c0568d41040e0cdc1798339059a02b410a85ed1b3e35a46ac82b71b4a1b9431d982d107635443ed96b68bdb081c05682150bda36949738d588bdb081c0568d828b33081c0568d7a88cb02ac1034215840e02b46b64207840e35b417986df05e6081c76684651d8e18dc6f18485042a1ad47628ebb2dee17dc30a868b0b32231c73f85d70c6e5942232c20706b71b1c762420786b6085419c82f30dda298430986150d8e081c7008dfb1a8e36fc2cc8da91bb6570c2f6420785e60ce4376861314c21b1c30a85f7042a1ad41038dbf0b32119478998471b8a3a2c24297071d4d119617986b508ca372474685d70d023ab2232c2bd090a18dc34588c70fb62134a5693031b65081e1798a610d8e18542fb82150d6a367c6cc82bd090a18dc3458465118e3504426820726063582232d85f1ad10d6e19b835b06720cb419d8d9508ca351a372cd991b4a1ba436d8337065a35d421587810f1d119636382f30dbe367c6d28d991ad2591441c863b1ab10d6eb7b835b1dde5bdc1798ef50d8e5bdc7428e991bb23bc21add6f7042a0bcc02185992f5619ac3728ebd03fa0ce419b82d30dd21b6c196830105fe1884215878106b611945fb8c7d190a325464c834f0dfe2572232c30105fe11941aa88eb190632346588cab071a1be447c48eb86aa0c0417f88eb1952322c640822d07221bfc8be48eb86020bfc3dc8ecb1fba0e4463d446597e62ff47658bfe86b70d6c16e84651dc60af46f4435b866e1ba43cd830105fe23ac6818cc31a0a335467c8c1506b61bd44aec39711f308b48be48eb91f223ac67b8d01094a1a149bc8f1691d708ac18082ff11d632fc668834f0dfe0e5c8be48eb8dea59843d0882b11d65db247cc30105fe300c6038c1118260e5cbc746e5842a166402197ab0cd6173c15082f30d6a1b947008dfb1b52377c31e887c8dcb3a6417986b50d0237246e2863d2c8a5fc2340c2f30d6a1a04b958f128dbf60f4766982f1bc508561798215065a0ce413286df2dee3bba10ac2f30dbe188c31386c70dca096c10a8d9e91cb011c15088f88f1f106c3b08c98842b0bcc36f86230c4e1b1c37282ff042a121ca0c801b2d221e3c47282a10e81239676386371bc6121403a808305e61bb43748eb50946593c45c88530a1e1f463268ed68f1f1ad417986df0c46189c36386e5042a121ca0c804b04b609146a38755857a121495d42158d6a1b1c17986df0c46189c372825b1d763bc4252863706720cdc169833b00c21ba43cd983d03fa091419b832d05fe0bbc41d87db109a197c10a807b008e283421889d9137e3b2c4e242158eaa08546d2876913be278450647698f421e94651475586060bfc1128c29185a00c43d080851b991b9619b86e90f360ce4169832d04be5bdc0578431055a3bd43a0983d1de21b9460f8c29185a1eb474747419bc636ecb958e928dcb60f42eb8c248dbf187453045eda606376a2ccc0431d85119618082ff180a0c0417f8391074230021b0ce5d121617a2179c6c506c202bc3628ec50d86166435a86df08ca091437282f30e820ad4177883b10721f6c41787e50bd91d067038dd7084600dc5c742f386023ac472992e708463a74179883b0fb626ecb5b8e1714ca38ca372c339066e0cb419d875488cb1b1436184650dca1d023aacdcd1b5236bc6d684232aa236e23a0c6c5089a1ad436285990d861b7c6e18df90bae1a0475246df9b8a37ec78a86df1cd91b960218ebc8dbf611c21196b9033206740d28e448d03397445c88c30fca500c3f185eda6ce319a2e2cdf705dd166605684658d8a36421b0c339066e0cb419d8d94840f011c76140e987ee0404a27403fa78e10bc1b08dd1007d037e01b92cd087901c621b84570ac6133a01fc03f0e2a01c42f8842f076a00fc1b0868300e20f24a2286e501be03a44b5806d0dbe1bac21c85c10b8a1f44a3984650806018c21783c90796081c2b080fd005e4bac4ae82d5277e261485d446585fe552ca87824280e30d8401f807108620cf4941407186c200fca2280df01d2081c218840128ba01c42cc82d52e6e018c017407185fe0d8421783b5079200fca2280df00e203a41e583c701fa081c4b5843106821f44200945d0c2a158438a85ed00c61da42378755290200bc232807b12ba50645be90bb2fd62c222f6c96b05fe4bac031876908de00bc21fc755290101c61b0803f288a037c074896b00da1c5421783c707960bfc21883ff00e2018c19e8341136a4a0c017420786c259b410343f98a5e6002103c361094a04ac2178315007e1c541fc85c10be600fc1b0842f07960ed41e483c70e2a5c4c34083150bda10c41ff83f90b82100c19e80df01d20bfc23a8207250619e48978613087e11ba2f6c6df2f622d0c3a085ec87f310bc18a868107f25c4c07e83c707920ed41e5878f010218c42268741053a4c6a3e8d4732eed1e3e34083f92e2603f401f842f078e0f241da83cb06c218c40958315089a1b943a097ff21951d063e6980128b61bde91383248dcb29a4219468186c21a0c3409713085e0f245a880fd09fe2d62340c3f901fa10bc1e483cb06c210c420184a50d022e44599932705ae020a340c2db01064c9c8a387a317310fe6b8980fd085e) (q (ReplayFast.packedGroup 6 0x1b3638c82f70d9a2da45b28b1716c62d3462f87b701d22384b0446cd8df20bdc38c80c9290621043668c0917422fd411780e88d9b1be4064948310820bdc38c86cd1796322411580e88d9b1be4064948310820bdc38c8729155608b40748509190d17e634b867f15aa2a6c5758acb15ce2ad411584a515ca14f43db86cd2c1223a42fc435d885e0edc2018c5918c20d4c1ae8ad498c3129439c842f079e0f341db838b08063164630853d0a122a6a29ec50915aa2bac37c87b70a7a5d2c3964c61885e0edc2858ae498bf08b41178b2a98b7165c2388435285d2f2611688d8924f2e0c53b8a5d0a12249a555cbcd179214245554c5986be0f1c2154c53a97a34ea628c6a9047e1aba627c16902de40b2626c3eb04560d54add4c3f8c861b043544c3da73e61449874c3b85165a1a61cc5b32f8130de26184c529c130b62d58165023a576c0038906984b106c13d944a98370a5c15a92d10c720014000826f27aa17a25f8c2c125e9234e05785c98e16172484588d320f11c2e2e4870a97df2fc45f74c19864e4d1a608c565244e1e3e2338c108def1f84b92420b854619d2083c1591ea6053c4df948902d63dd41058315020e3dfc3be82a307ca0f8c1fe843106ca0d9ca2645cd8efa1bda083c107137e3dcc18a8049006e11cc633829701be1f843ef84b5118220f440c94f51cf203ec9f28f7b023600747c08f830c763c441598199034a4f2c79c410796b20c5402480371aaa35442e78f71020e13143c78f7f05163df42e694972ed23e0441e87cf1ee60a2c35c82b711520bbc40fc1ed23cd17362398d551aa202047bb85cd016201f476b478f85465fca2dfd4050c75041e2e78315009239e407d878f020e1672105cf531eea11cc4df8d551aa23dbc10585bf0bae3df47bf86c70efa19cc381cb47244d16fe2df8f7f053a1c0c25a80de8e070a7423994f50e063df47bb8f8301be13fc2738501103e1adc7c08b0b90e24ba40089284903f34745858eb91a511c0e14e8f7d0d8a3e047b995c327c916fe239877d0e06489c2df470388e635546a88b470b7f19cc3638f7c84173dbc7ba85cf0416306425a80df051e3dca105cf751ede173c60d8f39006e11cc6a98d4f00e63dfc219829d2cea037c3f087d90fba1f8c25a881f29ea3dec24195830012012c7bb93d1041621c42439419069e1c0c7c085f7290618dc232851b0b7e210428c87d698373dcc2e78f6f051e5c9406f87e1096a230460c8f7f08664c0c7c088f51eed30662398d551aa21df42b28467064e3df237bc325168e1bda60bd4490ac53056b228f70982718dc429415982ca05644df4c11864e19ca603d5071b0d301639387250881300e36384872cf12ffe9ec93f68b9b118423595070bfe173400f941897fb11d49f84bf786660cbc0e44bf3819e520a5f8cbf118961e846244bf18f5a1e9c63a4bef98f231343dc8c76864f14942368461064d2fa60c3971097cb0d7c1b2822297c32efc151970897bb0a8cc314bbf8ee61de4a40432984f20ca22b9c74527d50fce30e93c2835b0fcca6081ad1022217a223c78d2a261a3c22885f70ae6134c2234bb18c8611d43619594975b14bc0a34bab852e4f9445c88c30fca1f8c9fb800118cd2e760bf8529231a4a2c0e44b8f852231725c2c73d06f12e0e24484a308e12e061e6842c96fb2d2483280af1f292d2613e8297169249ba5acc0c10092062c18a84c301f52d2e244852b08e1126e24d856292d711d436385e312d619e25a4c27d16920a3c92b85e524d92d2613e828f04ee495c5a58f8700862d24936825b293e38e25a5c67516931b1c9364b4788d6566cae849bfa3d247ac4df827d207a02bc7b649bf937e47ca5a1c483057a1e343474b3588ea4fe202fc05f0c165062584c6c30d5d0ca615b8328960b0a9469f49bfa3de3db4b4689bf23ed2786ae68316937f02b487780af137e40f24efc6032d6926feb9591e8936b09f4c2b8316930b1d9c667496b8ee61bc24aec0752f0d23ae17b83ed27c21d022abc5572f251cc61b4873091cb0da4c2d4889880653ca3c7c315009245da3a0c6ff07420c2a39bc7092f391bbe09f8736861f1c04101830f04991bb607a80f9062a0652374c487094d1b9613b86df8b9e037a36dc6db0dde154c26345ed816e56fa2ccc207098d119631b848511110d6e141972a85e70b0401a828311dd0a1614281a5033e37c47868dd2850b37d4780819d1e1a38fa045cd6d011639fc0218e59004e550c75d4225a6fe57cc68242158d6e020a103c4732ef5022e76281fd01166114103408b811635b405687411d9a5a3475d42079b76022e0578d6c8063022c1038ec71d8a00c413b82151cfe3a4c14582891b76317402388e50c465eaa10ac08b040e3b1c01882851d25081e1ad808b8062081c04582790d8e3a92045c20701161b1c2264207811600c4103829104fe39ea103c08b00620854745408b88ca081c04586c7006261346e142078062081c04082f2840f1194103803104ee0ce419b832d06060cec17f85ed0c46166411245ed806209dc19c8337065a0c0c19d82ff043a166602398431b89081e018827706720cb4132820688cb00c413b80432f56096c018984d015e370a179c2973081085613c8ea6840f1bb436d82ff0bd6005a018c59905e600c43638a612dca081a018c5ed1de2085423285ed1b8a) (ReplayFast.packedGroup 6 0x3f44f94b6396c62a243e28a66974313a45224b69951a1e9c5444b67881e0b425b2c22116c61ee43d396cf15192d365b28b4d13412d964ce836514392d8e3dc87bf14c52d6e49787b912352d363da899e962f1a5c3064b098b06136a4e2c7230e8652023a0c34d0e811ace234845f0e320d9434186b28d371a6c4e24ae995d22682575c439005a0064b4c87070be12b9e5738a7895d326443dc899e95cf29dc3dc8a188e731ce45428a7d0f5a287256fc46908ce0da4c29842c8c8319045408a7d0f722872565cacb14c6299c3da8a5e95972b2c54087c115112b2e3dd87b714f91ce639c87b10f862a3246cc8d90f621ef454848d9950a1e9c540473994521ea451046418c8228943da8a208c831f0c3de8a88896f1f0c5314221886a3fa446c8435217200dc041822125b65c943f084b7273a175c73b930e896f10d446c90b92536190477f8efb096e11a422b8bbf0cf21b1c9cc4221886a4a6c46c90b90c823bfc77d8221273a2f842f29398844310d49cc8435096e236485c929b010600dc63387dd10ee1904016801904b657a411091cd0b9e23ca35fc801105e5a82320c8e1010612dc7ee842f306d12f61b28682896f236425b8435217112de5658083086a454c13b94310fb24e6425b86c50d8e4e7c9ce9645261d12de320808315ce09dca1887df10662b7c22b8435096e4e7457493952ef64e340b684b929a2145c4ab8a37246e05f426444b7886a454c77f8ef91dfa3bec13b94310fba21dc3f087cf006e2b7c1c5846908ae10dc1518bbf0ce64b6c9878a810b9e51d40f782b5087a1ce413784b9097a12dc31f978a8c83020c21a91531dfe3be477e8efb04ee50c43ee88770fc21f3c01b8adf08d2115c35a8aeb273a0a8c5df867325b64c3c2e79577087a395c35f84bd096e18fc3204aeb8d6a020c573827708ae10d457493952ef64e340b691bf0972195c9704ae9886a454c01b848325a24c3a573c43525352b96a3a867295bf10d446c90b901062b2c8a98c3d04ee10d446c90b9006e4a6c7ee816b0112020c20c8acb0162454c3ef88190fc220f456f82eb15c70ad49874adf886a4a6c22b8019004209149cc94bb00de2b562d09702959710d4a574ab58bca0aa22b5c3650ad5236605788d8935b575c50549a78aaa039c264438f871e26b41c989e4871f0e3c1c689a694931c941a083450e462922555c2e51359244638b84cc91b310d47f44509945e28ec277c437086a1424277891d26b228aa10cc00d00124f5c3f289108423084410c802e842700bc46c821303f52a6e02a8051285d28b619994a293bb0b0484249778db25fb24b4c4cd2b912536321848b1611250640a87f32b52001cad74927ab56525248bc55d01e2158a48ac0f72a7203ca488c19d14591b2e486860c8b271b2c2c9816b02de059c818490d891623e662894570d5123a629685e091c33f74149808291b310e4a71485f89061444a9f47558d720a5c3aa82bd0002501a41bc88d0a191676036859c90171d0c38287808f2b156caa9471986ca5172365c6cb0b26409c0ba905e8df3509c27e850918ad1b3e815816921291b3682b827f20b11a6e4ee87b913b11a5670c80290249164e2c991bd189e428a2c9c6cb20b512b625684c68b2304041f6944e84971bfc0ff830b2cd2092a29ec1152e45092e16b824a893f148c2b14179aeae05e4405885e886730ccb4041ad826606b202bc05701510d7610188f881970d44bb040a7819e032c48a407180e2029c201842f079a31641ae82a70542024c03d840308620da419993e7094a127c29e84330f361b9c3a6874b18b510ce20193e708620ccc1b2836900f6129429e84330b1a2c02219c6c50d2a1a5c2b484a5130210cc493844d0b22164c4b4898d122a2f244f845938b26267c4888509132d164e116820312ee249446c8a708b2324f44a0820312a514f6444942127c61b9c3a5951509c62c021aec40308620d9403893e70946531c1ae888928424f8c3a5869d1302533c010801929890d7620193e700e210c4199836506d2128ca63835d0b1a1294580435d86ba11a4aaa435d894a127c2cb8b83086e3b5ca174071885e0f341db840308620ccca5f80710d2a0d740a28a43005616445c1435d80e21a742018431297e0ccc9f3842f079e0f341db8c5906ba1e742c8858b0b2620dc25189810ac600ac00c80f30a7a253448684f112a114f6055821a87ef1c04101917c86bb1a6c34a87950df20712038c40308620da49f3842f079e0f3462c93e30f365b3c1fb85910b261b54015801901e601c446540a78a7a0d74201843106664f9c21783cd076e1b343a586cf0392071405386f989462b7a367c40306ba14f49f3842f076e162c3ca83f713fa142448b46cd8f3a162c2c986cd15ca13bc57146cd89ee142466b453d88060d74218836927ce10bc1db8ae90a7a1e742c5859319b613c466c453d885e100c1ae843106d20edc50194bf0e9a0fdc251898087ef1d2c3a68403086252fc29e435d885e0f3c1e683b70716100c62c835d07ee530c65b8bcd16ce33741a881cd02020324bb088490bf31f4c090453d97064f8a1fbc42f076e100c9f3835d29862ba21aec40327ce0d743cd8697081a10bc1e783cd076e0e2c62c843106960d942fc84a50e321b346008bc316b632e463d8cb502021bd411583f70a7a1edc36796270e59)))) (q (q (ReplayFast.packedGroup 6 0x2684a1d8a790f8e2a041aa82e9045a281c38e8b092f3a0be41f48a531266040cadd40f181c6088453980f10f8e08bc21d8a3e845f006421b802b0e6e1c24c2d822f06c62f32078c0e3152205e453c8a73087210dc18f8627134210ec51f8709287603c4503431f81c62354539802d003210ec51f87091382088c5f041798c362c5a078c73712660d5c5e180ed845a0e341fb40e3844210e421a87bf01da05e4071832b12a22f243e386a5081a0ae452e86d50e9e29644e089fd132e0d741c88355045a24441fb89eb06c603c418f8c6d06410cae07180ed02f20fac1958409099e2c2420686d52f3a109448e84f51455109621d892509d6291a204c32b04421ef439e432b84421ef4383979d0572236451b892b16123162071c0ed02f208843de832b08120fac29f80e311b20ae426740e384421ef4234845f086a2c245fa96cf01c61b54bce84250c2e0ae435644258e7a1a5c2b6843b139e26645368925148e10944ff456d9392264c519891d145627e4212c2dd0e3a040c212453f8c4a133c07186d5118a1cd2267ca7508762902204c2210f7e1f1c4e6975f04421f1c4cb835d06aa08ac16e861b0c42297452c9439116e20ac127432b82f208843df832b0f8e27344ba975f132e133c1aec40914b20ae615c835c899f0b7411087c7179210e421b861b14ba1c7448887370e12248ca1d810113fa109617c8c4c8813173c4cb802d003223541118ed313d50cae07684a506550fae21b8709045e316c26343a580de3f8a1b5ca310a0224921aec6250c422baa195c17904421ef421c843712ae23644ea897b045e2c241f58a3714961c7c21d8a6f0c4a1c1c4ce979d28760d5411582dd125628040e982f907221644a2042b98cd631e2117c4370aaa31920bcc22116c61044090c4a50c8103b611087b908220064015814f074a0484063832b0c822d8c3d68b6901da03cc497958501ea31f40ec8a0307d205e44bf840f0b165a0c1174179886e04cc0bc8535098d03b60a7822106562d8c3d68b690822190406383a50f7210d41b5897f039e0d741f680ed103a27c42048a4f05ee0d34bb08a030e3e041442094530e9e2584a27880d10de10342b481af084a0ae434d435d839e031c1d2814f003200ac07d8a3b18fa14fc50183e9026605e2195c14f003200ac195873701fa03ea195c14f003200acb4d422f95ce0d7438e814f04422d8c3d68b690822190406383a50f7210e421b8535098a50ec50182f907d21024076892f06ae07640bc813312fe2d9468b869d149e1a6c081822f0bf20caa204c0c7074a053c00c802b13e203cc1a69761108221645c2897f06d7103c89e435d8e3a08843d68b63082219043dc8437098e505438b9685081a27c4527869b05ee0d34bb083eb045e2104a27810512fe038e20780e28243053c11087b908ce115c21a835d099e04842b28c891475048611087b90992048420489f08243053c1108b630f5a2da42088641074a1ee421c8437086a0bdc1a69761108204845ad881d149e133438f86d50e261034538869b07d63214574861106d62b9c643822f289d04861d2834d2ec221243e982210f722d8c3d6843703b21334b428a4f02060482267c35d0ada03f40a78c8109920e9411087bd1916186c3138621099e1d7c3ae853f13ce28cc4c98a31069a5d842dd82030bb6211a645c435146e322629f91c4922308843e38a2f0c4223c621d8a58918b1894313873d94de10ec51b456d8ada0d7481a80af1ec915b61ae814f1902132421a873d0ada14fc0b08a4116d245d239ec14f1902133e21a91c486bb0d7407e82210f72102426784bf1475133e21b8717099d10260a7846708ae10dc488435d874a053c11087b90822119c22b8439086e10d41ae85350ac6159464086410f5a27c45b482f7069a1bfc0648b5b103a293c266871f0daa1c4c2068a710d360fac6428ae90c220dac573822f190e513c42b884111e222dc3a085d70ede231439e867f0812280a643c0ff025532161f5871f069a0bdc101822b0e822104a2780ff020a25fc207909e86bb0e9411087bd190e132464280a72f3a504c37987072ebe186c25f8a3113ce264c519834d06b9321e3dc89f1019e132451d40a7814e279c064891c990b28dc06789ee99072f245148a250f4a284a640c46708ae10dc2b2870909991f1e6408a810f8e299a640c7bd0f7e297a63bcc7729ed31f621c8437279a0c64a1d4b6988ce00ac0a58bf5028d1eb65b487b90f5a2a42488c9110ac931ee3878437098d1e063888749077e1e0263cc4390e0e18842f544b798f212dc52f4c798f8e1f1453e4c7798ee29ac3d68a6298ef1f143d98a8c98eb0cb42224c7194b21f145384c6f89ce291a636c02d0032188431383d2961310dc21a8b0898d3107462e4c658e12131a630c43918bf1c1c2f94c5b8442119c22b8019086e00ac4af85650f72256c39b80fd0e122f3262cc4eb1495315e53e8a850f422a02627c70f099930f61e5940098130ffcbdb49bd937a26e43da89b6936326c44cb89cd13d6092c5334c01826607344df4bf58b16258258bc439086a2c5a5f0c9a114e63b4c4f94bcd81e613325e5c3ff29ba1a0a3d5cbcb0f5629ac3d08a668f571eac3db8a9097972a2454687a514c526ce21c84350d324f12100c9b303fe08044f64bc997922a443d98a6697931efc3d38a6a9787) (ReplayFast.packedGroup 6 0x146a1acc6f506b25d9a28dc9f301c6100c1af843089e300c4278840327ce01c428d84ef0a7d146e278807108064f9c28d853f9266142c544451b89e2100c9f3803107ea139427f850b123913c625284f08a135894a0f8dce89f7252421d895289e313c45098505144113c6018822116c627141fa870d18e210ec51787c5147513be38689c489cb28ec21d8a70896f31d44e2443f842e60e2216c2ff0e221bc21cec39d1351109621c86690be5103625b8a1314421f0450e4409852a2df21c8c3910a125cdc27d8ba087ef1b1c3c243f58e1e27121f8c28718b90fae200810902890fa67fe8fd70ece3fb21c8c5090722140c27e8a628723248c1c8892e87470fa448f83a312390fa61f483a309e228ba1f4ca4509fa28aa1d3d42f022a166a1d1c4eb09ca248a071c0e300e22892074c07101d22a42187c34f061d0e6e47e872c8733417c3b3905a8413058c104439788d626520b8c29f02e10e4627d84ee8433054c10c438d84f653c21bcc43716950a160cc828486d70e8c1d341ff8f6207fa0d6c5230359040e08e810286bb0d9cb2f435787320fc21a5c48b23f90cae23994f486431c14398405f8922017a038c75700e10bde0a98eec84d311f4be8424f89225e32125c3312c8108ae35d9878843b01e4a5b4209a8065c120b8c03302e1081601995ce8403116c74141ff8d6a34d20e2c1652bb506b62399874835305a4a6441798902146a081c03b281d04061488208819705bc52d40c98d8a5692038c0710206088408080c915961eac38c945d06be10bc1c5834b0662100c78780cb133e26e44ec824b13e1032e3db89b080e3040c110810101921eac0388aca8193040408180e9044210e400c8021086a12940bc8403019610c41b2836700de03244ec86a50c623f8a064c101020608840748179080610c41af89f106ce24bc0718365169a0d2c217838b14fa0b7c115824b049e26f4412973128a603244ad40cb820608840748101094a05e43da80cb0e8e13cc52540cb84421ed4285892a819303240654179951a1ed45424105840226644c6820513110406080822f020603a40829867099d0416a6181028203040c1b480e904420414a2e8100824323c4517410582060da4082945d057200c4390810301d211a423384cf13ea1c241b5843e820b040c1b482b901d2041425a8120820b040c1b482b901d2041439b8121a8ba133a082c10306d203a4090810528ba24da090c2b906d21c241ae8a30820b040c1b48683057200c439080e90e622704a40861b15be0e2c090810528ba29d2090d45d134504161a883f7045608b44e8410381d2038c1108439086e28a409089e5020a06a450987bb143a0ae40bc8103142e286448d83510876282c384943b138227dc4c88397045a0fda0d4c10501c603a45148b09141e08bc2738a0a820b038c0824133835226fa090c0e301fa041651082210f6e048450941038572285c39b843b1415040654287bb14d503a607182210f160cac3d5835718ae0c843d08a21020208843d0873b01d20ff44f886ff08ae00b400c802b085e10c41c583b707720d941b389b9012a256c4cf821d125e03cc0d681ff01921f548ca9183205223ec0b682970edd03a611087a113e21cec38d84670872008422f802b086a280c1fa842f04d20f344ad814b01d2267c1b286110d661a0c2188a7713b21004342897f015204cc906921d056a43f2074ca2d072e1bfc17b8435069e07144ec822b01d210c4200897f06f204cc42e89bf108a213c0e68bf3020a24bc51d881d149d03a617b832f06ce24bc0649761108203a4081944e838b0d3c1cb82f707fe26cc3418a7706ce08b449780c92ec2210442c944f06f2040e081897f149e16140e2426984421e845018a2d13e20e5c1fa86ff05ee1cec38d8437086a26e413489d907fe26cc3418a7706620d2c1b28367035a0b344cf892f108219fc11694550f26513c2b4810309c6293a134c2210f4226e450189f1072e0fd437f873b08ce10e4015843507e209a442e885b108a24040d68431080225fc0a6838d0c221acc53b868524e21e4c0cf920c871b26e44f8802d0032267c10e82d7296906b61a58365061607fc4cf41018656038c11083210f42288408083c9085d04061af836b04421e84501895b086228b4200803f12fe24bc08081cd03590dae1af83fd076a10b20d6c73b086e10d41cd81ad0ad215c426d8a4e86430dac51f832b06422a221b5c32b09fe2a221abc7a90f462a22195c22106ae0dac1c6822f07220fa4c33832a87d308841b5838d045e1e8c1ab98670e790e4651f87a3146d0e361c687a30f4a297a1c6ca810f5e299a1b5c2b906d629cc1ab83690876616c51f436b857208843d2838d14b208bc518836b2e6e31ba1b5c2b9045e0daa1c6c2210f4a0d5c1b4843b071a616c517438d86ae0da43c5802d003210d411780fd13ce0e34a0986832ebe5ee430d967d1392264c519868504064b621c6c22f06d2279c1aec02d0032008421a975f2f72264c03782031f410d5e3c580e30442289464187a3045e287450582b92bad038e110841101c61e2c3d38c830f5a236411782b9147e0cae21d8a72864310d4285832b126503c62c1832081c703c40718a890a1613cc499973714a50cae40e832189e6294a18fc50b126503c60718a91044210e421b843501e2189438386170572)) (q (ReplayFast.packedGroup 6 0xb5c64844d78546135a3a2c52d0c9611c23a1c6a521091cf67a998691eb90c9e1a3834103822a0a108c49908f2190c36085db2d8e0c9c96982108e73200441781388e6312542918a7f08f601ec28d864b031230dc99f44258c861b0421284992d8d1cb620c8e1a8e470adc431471f8cd231a4041471b8a46125c23847038cce1c0a383c76725ed1b6e0bd86b3817e1a9e94584fa8b37166cb7185948d4b0adcb0b469d9eae3e94b2e8f6e8d370054b1d466f82de30e2335c5fd30c119a620c932a8c830b7c60f4627892a5b1c9fd84708c4b05bc9ef96068c4705bc0ab8f748c434c047ac42118efa19ca00cc0190421084e00c82128c2300646034433803210ca2b9c0190ae5155e00c85568bf300645c145f38032553211cc019047117ae00c886c84630064118410b8032042a2edc019268d045e00c81168b770064acc45878032161a2c8c019309515c600c86a681c30064070456d8032283229fc0190e89146e00c967689f7006483744f180324fca277c0192b0d13b600c898088e3006423840dd80320372106c019041900be00c802e89d305844df44e586e20dcc53289be899f14bcbe98bac897b0a8c6764435850254a2193c0190d8211e49a38327086912de23d8183018a599a234c1992f59119e31e82b704f6575428b800d1fb1117e205949d05a50e1e3a9838688af231c6a244498fea0352212c0190c8611f49a386c1093201ecc258425064e17f4af395fd187d10fe3929754887306f402b443784fe2df221ac2a92cc910b60bb89da884b0064321849900fa11e460c94fc807f048c01f440d8c7a0adc43f951288070f54a1b43a5846e1864a2b43a3969250c21c7c38f17462ed416f8bd0871f0e3c5cf82e117490e3e16e82e91779075e57781d703a6073c55043698e26535a1afc1891a7e01ec2948108863b5fec62e4109803202fc0228f03028e4a2c0e48bf70212044cac2831d01e50c8625c84bf2361036e06d8cf309da33aa06dc50509e633a206ac0db0006035215cc4d32e69090e00c817f0a5202fcb08928b231a11ec022906f0ac658c42c48bf72fbe0722120c4792f361df4410422f855e2b02110c3cf055d048600c823b048200ba082c01929e630cc3ce40f180a6090a074c23f1d01038e03e82ce814f0a6c5c7402b8832532a00cc0190056038a038c3cd278100ae038802b00320da4201840c805b4e9c9a086b9275100ae00c80e880430ccca66401980e25d6c38284b7044200ac3828721087210dc399832d289231ec00c84a50572048200cc1c7003210e40158721086e1c14399832d289231ec1b6832f06620884234802108be10d4216806f0c2e3f7c35482cd01e100ae382802d08ae0064010845f005610d43c2872f038e03f4399836d020a1884630806f094e3f0c2ac822f06be341c0538f5e820b10dc21a87050e660ccca1780fd038e00b43c28221101604142ac855b0745041600c8437005603cc2669275094a10b2016c02d094a01c43908705084a08841178105138a2efc1d2836306d20db4216867106420e3c62e43a5888a01c2190c321143a267417189b686430e944d187b11321041663a8070805b01c4016801908be10d439084252cf259ec018866f0cd251b419088d5177e5a64082838f259d109618087490e421c14a40439d879e10ba1c7c38f13ee0e744f14121824210944d6442d935a1cf43d884ce884b1ecc26743f58302609a1d2c2e915550d7e49e894505d2255a078cfc30972264c50582dd139101c6078807108720064010845f044203a4386835f0e72146c1d284bd06ca10c4217834108020f441e78bbf0152266cc1d85f2874b01c4110835f0e72146c07880e90e1a10e400c8021086a0fd42f885eb0ce25bfc61e833f007e0e921fac2210e7203a4bd8842f0e1a10e40168019079e0f2c5df943e872352f4b2f435f81e201c4074870d087219a42f58623084a00c411084a518ee0fd41af8335068210ac1e7839087eb1e14b31839187965bfa078c07101e20e4422f845700e203c41fa84a7006208841af8c77066a11221fac55301d10d7e038822118ee03a421c843706bd0e4663d80e886bf512421740f181e21394252839081e3139403884cf0e7a1ea4110407187ea03c427880e3080610c40718071005a00641b2835f17ca18cc5f0440d8862038a1fac53f07ea088420680f109e21cf43e184e4881b1c8c3a1842d01e213c421f840d13da10ec4f383f508ce08821fac6db07e910b621c84370859119e4f787c113d510fe07884e51442146c1fa440d860e1d0c07884f108ce0064015840d07ea1cf44d6942104421f0409093db040e10bc1dd83d1079e053407d959f043613ea206c337065a13c41108431081903c627880f109de0cb419b843f09d210c450e44e981e213bc04584350442108c730443f887e13a43e1822089d315b4278843f01e213bc110840d866e1d0c206879d0b06283c27486db141515b607884ef0a370cdc1968430887f03c4277808b066e0cb42788a7d087e10c4510443f8e1a10e417482e7133e10fc4dc431f80da5c3a078c4f10a3614fc071840300e22a2407893b5063d03c60388403060e11a422b856d0cf215c407894208ae310e436a8be30bd65bfc12c84308adb01c42019731076e4f9c516895f16d2281c4998c01213e260a29fc4f108be115c253451b80e2) (q (ReplayFast.packedGroup 6 0x2476d4a33856a4c82518c4b925ad11962329556829712bc258814a945f5a3485e4a2b9ece04747ca441d8c061072514cab90a1630a2512cb070a16348a510c01d01f5257639680332ad620522b3c5110c72257222bc4810ace115a50ec7e928fa03ea216c1772dbe10b250cc4f31619285e0d28c2e9427059c54c4a0f8462097a506c5111245282e5fb965e940f18e40f782b51fb1280eb998c7e8d5b1ab41c994469403120c60d49ff9606142c68f49fdabd6045a4fcc19d0f95214626284c30c2108b6b46934c809b0a5c35c8637057a12145d5875527ee2424b0d972d0d1608b4b6b804d07f621421e9c24507a527de0198bb293eb586c232c7ef08c927ce93192df02da41ea4f8cc051ded275601a8cce82bb05744ea903882bb0564860815d20a127be15b827d10da51424f6c0b70389254e0b696b327fe254a4f5d6a528c6551a4f4c2c530411e6601b8ce28e9b4d6c3cc874d08e11f3623c80372862577c13b814f0cea1f34ba349a5968e11c23fec5590ce91e3e3fe816b2b6d1c7608d951e8d1b54cc91a4247856e091a206c079081916f615b94a7195d103635d848108191056841930120e109262ab878e848f18f44d2930083570a4c4f4400f857a1aec240878d001e0a3cb9294090fc21f641248247107a23343f282f1139e1a34b0d84150e3a16f42fd81ab10a127a6a76943093cf0ad498c49e59a4e4f8c67849e38c7a41fa4d2d6f90d191be6b9996b087cf1be41f347358e0a269439a49db8c8a184a4ecc2b5264927568e9816122fd26e623c846b0a4e14942f0867291fb1d4c871888980fe11c222ac45524491ebe12d95bc8933126416487ae90c7096c8d64847892654223dcc4612149173614a8862884b11ac4444211884a084225bc525096d0d663dc83588397072c2e643d7908e0f5a14cd40d13710a0614c82808e4f179447e43698e4e0da2335c5dd0cd5111e240844692d717744b548eb80ea304a376c0490dd91dc601887708d97170436545cd83161732385c64f0e150d3e1a688ea81db0d3c07649d18d7630924e7c6bb1685119603a8464939b1ca499345eb80fe17aa4e4d421081527161a289c489bf137c39949c586820b2c21f49a581fa111412c80168e8f2fec3a38c0e8ebb1d74683498b866224724c3c55d122e5d0a171c9c505c6261c16c898a85c70b8c16e89a4938b26ac4c782d71385102e604840a881f190c3b9837d081d27065c4850b15410f9e1f38ac0937b0e4c3cb859e91d314ac47449b991aa505c00b49b7807600dc78d473591aa1cd400b494792b213fc4a349b5802a39f24d9cb29168a0ba459e402180424f224d6c05f13591ffe54e87ff16e91ed65bc8b770f422dd23b4c76916e62ccc16e8b568ed31da417082df16591da659582e9169d1abe6528769194d140e5c6965b17362e5a207c52d22f10eae39383aa8817314416586ae824b4efca55402980923b0c111802903ea03cc09295a68727103c20586ae86d72a4c58d8503164508964d98c3106d633041c98cd283ff4dfc1128cff03fe1ed468149b3882234cc61849b1817e0124b3880fa935b5b8c5e394aa8ea71d4c1c149a98ef21bc2360c04502f65de220ec05f1239027e36084910c86180c04f94f900be0b2a065c763019610740cc9805075d268e13d906a8ffb06940b587fc93431ee428642fb861212ec08e87f6837f1f7c41988190fb2221c0b681a5090606fc17d499f902a204c40087e52d7d26760d2816f292a5dfc4094999800e56724cbc041123d265602095eb123d264e0b3925e93231efc175498d834a52524c4c5b1023a17b24c1c42f1751260620c8b3888530cc421449538982254cac6497592ea424c13c90828d030ad40d29646837f06fc340497f86220982140c28d050241fa4bdc2a90ce925d6141828f25d925860bb96d527fe5512488d6db12221e7447c495faeba136c292856492b708c4130495788f214a42ed4953ac6615223fec5ad0ff921a6be288692de11dde23c83230e2e1ddc2b24951860a0bfc19d832d305125262d5936e928b206492f493d811e2ea249bc2a7064904ce0d281329113118444486ae9267095448e4211aade0842497c25b09ad189e3a286269257108c2d981e68f63108c2d98cf08bd31ec42f4492588460bc4ae381e6924705b45ae491f80fe02fc017491da2821ab248dc91b1e790996196833904ca5eaa48dc28d1e85244619e9457013d23f6151955c91e3058408348d98516231614b8fae87e323141f88fae918b0a4c9b848b7a8921bc41a4837d07c522b6436845690ff0484309486f82ca466a436c7db105e26d2431c76129b1216e0b6816523a121260b5884890b305b40b291d2909305948e1484782da05ac9b6482b852609f497e482584fa449a105c77d0415203623c8d9c87cb1314ae843898efa062c151831507c60f941fe838890175844b7347d58ec60e523e9c51711591d7600a96e08c8f191c3ae47c78c7a39023e2c32921151f0e13e8f9a8be717cc0e447c1897244ca3dbc7b70ce51efe12282e92e0601ba3ddc2ad16811ede3be82a88f67060c294847b300e158c33389e92c211ec63f682b530ed050e0a1802e8f5f1e5c35747ad856a3ef23d5cfd706e63ee23d4c27b0f4b06741b9815502711dbe28784708e8b12543a2475d8a5a11c23a7c7671fb91d2624b980a8e8f) (ReplayFast.packedGroup 6 0x175c31b811d097e42b443d887911822334447865b0d0e1e8428647fda03a19fc3fe88bb14d61134859848700aa5bf44cb904d16564222535c04108e6022c6de80272126121cb9a96f72dfa045c291848f040e0f943b895c891771214239867f089a40d484c90b3023a12fc15e97352dee11242fb904d00fe14a476b981925ba42241a188d1159e0ca425586b5040e13723fec67f2166121c02a96fd0ffa265c2269099219641340ce890a8ffb113481a9099219612fc51f47038a5229aa37cc52914d914e62db849e889306740818539014510d60b38309089210d2204c249081202bc7c74409a0be09265f28bfb181602bc20480450312254412486f91e7509262438c0508f601ec36387032cf6092476b46f9890e02bc2048f89057a062423d807b0ffa34f440389bf0df215ce2db832b0ae6127a3fec0af08123e2415e81890ffa0d7c4df86f99f321be47c847fd840e0cac35a84b5180d10260578f3b090e02bc45d8f89180234f420486c72cf60a94ac885e50ff91026612840898030af423d867f00f61d3461486c70cfe3e647c886bb0f1a3002614cc19184b1aec35c92b2917716dc103967b0d6a3e2460c8d3d08133e5415e8f991f16102420d88bb2c9d30667aa84bf180d28fe35c8a3e9817302c5fd4c138656127c3878c0fa84a2d9a603cf851f2a28fc7c44bfb8cfe403482e906920b20af435d8bfb20ca1b1c10380b120c25cd43c6826718030b3c6574bfba0ba403482c80b10c6e41a435d82bd090a5bdc2fb868b118e233c41787ef27ee0024352905697eb09fc7914bf3857a26625f5c6bb05e12d9e5b3859697cb418c5f1c0af1f251be62d486f896b712142d48b5a891f123c291847096cf2d9c2ca4b89884627ba3a3c74717112f86b7e8996979b0664be34ba78a2a144cae24b15962a2e9a5e4c42f192d2f1e1ac850c801f49ac932800f24e522de18a8b59031622da5d1c47b174508b6116933697875ea488f4bbfac5a4b025d1c529174503460f0937d01a104f60be813c96b714745ad4bbdad1a40ba5d9c16f09722ba25d2c4bb2ff926c60be89b09747060c2b14ba1a87a1fcc446960b01aa51a42864b9f833a58aa001c19d00052e6e817872d2141105620a9092800b5cbc00288ee972f4974179926a800b0014ab04361856a0d8472e4b8f9e860af47ed4b899712308a5c6c52f08e11f0e14787c297132fac6224ac195820af415a931c970b3b7405444918c0612449748d0909b92e0e7578fd296fb007402595b117592da6c288fba835710640d54a8daa8e06745464243830656441214b2b84f22caa5b2cf3b30a23e1a5b1c153020d2d7625f9192858b0b147914b5b80ea18dcab896b0900f14a40bf86b28e730dcc0ce87390fce59540048007100e09ca5abc43b0cc1188e1628e2082c7058c7e98f8f02aa3de20b1c1630c463e2a221c48f08852d36a698fc296973174a16816b24fd2d1e24a84d50c0654124d2c4790a5205fc4d28820899b11e42388525099a1b5c38994fc8e0706243818d3e96870dcc14497ca827718e409d4b39850607bcab0943096674d4c16092f2965b0dd4bc54443a84a110a595c19d2b692c5ea9b80d49613067492243ab8aca34841d59506880b10143a84b0785823eba09dc1570a2e0a2409d416382de058c4df48e78fd21374298814682c3058428b807311cd296e3ed88011d82596247ec5352f4e05cc7aa48e78c7a0a1c1b99854906304cc52d42f38c7a0bca3a8c3830ea223f23a7c0f53046239a353c52f0d4d1c1e3af874e88931124418442d853e10b209dc13b0e0d2c0e71a87fb2b451b6e29786da82770dcc09d4251862a0a8c743817d136209448dd977306f61de41f1490ba606242cb0d49b1862a26c209ec3150d2a5ecc9459333027a0d22577cc1f011e2d3a575c6b92dd60af4461883f1d5d02460488b3c95d31d9c2eb962515d221ec2288e0e95d35aacb124927891e293402a8994880305bc2d3892687fb0ff42008dd495cf14bcb4a4927834a249caab404d809a452256fc8ff0fb228f22a3c7670fc21f7c46088330a8e39a2565c51702c25aecb4e45378a6e5892560d129056e4592555c29329f52a86255855c8def175c73b86f695330a5c06f404da712319c3ec87e50fc2233441e8ee5009a4e22548c29714be0212546d3d92c352a2654180a2950b37648084a83856a0af48464a81a8ee0e5414b90a091b7236c9b9962e94fb561425680f4848f1e3412346f98df2562252fc7e114be1f6253cc5d7175529de14994ed010d29d613e8a19856a112c22888ee93ff27fc27a8a1894e74a9c9ee420582e61d7ca9182050fbe1144bb14a41856a0af498a404d9dd201324ccc2c120fd000e0b095b900062662026c04d271500f601e8a4094e3010c069811b148929be08d8875808629123e6c7db10ea1f32536c4b514d705fc51d4a67ad1a4262531d3412d1a4d1252fc83d119a1f940264a4b830a14a45254a5d852e59322f9c5f323190e161c287d91a19296e79d819f1e7129662d587ca94a725143f54a4b94964632527c037034a0a4c20c816b010a1f7c40c947a94974a2c1358dea8be714a403f804902fe4a2c2f94a478b563a823e5c4830a3a05543e54a4584b6547a3e5c99f0f9529062eb8ee12c4928fe31b85089477545c9458257039128de19d833900c215b21b0c3611172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cec28926683a30d6c93240d794f2614493740d1a4b2614492b40c588120024194847b015e03440c18529018a34fc1af8f03251616dc24f83c311d9031609480d7030619fc0e880c5059e09a47ac8dd903e63d9c0cc96dd07e909a615e8183023a12fc54b8a3f04d206640e78de10f122b3400a83b72b3d09a615e961b03e61fac7dd88190d8e601c1538ad30b4209a455c40c58252060c23d832305ce10a40cc81a50f123d8c06285b70656313c24f442983e63d62173c529030611ec03d8743097e28fc1ca82e7034a3f5424485b70f6611c2173c1f31f6107460c1867f1eb604747d782c1059e2a5c0f981a503a20b9c7e341f3830656d4388827706e238b400a965681af1ea40c1867f1f3a3d5c25f82bd03e60b3c54b80d7034a07447d282e78b6e2b4206bc2bd1f36060cb0d87eb1032035c0468ab904fe3ea4363980715a61684134c2e703d1035eb0d87e7105e1fcc4268f9b0c7a0e2c15e803b090a567c1fa82771f5209bc35c800d03e259248c593e501ae1becafb41f39f3a3e7c20c8167153a2a5c71283ff0851034605780d103e634fc13b843504d229a4155819d1efe37647b842abab6a242c7dd42699a7e09dc022818912a218846aa873f034a3dec29184890b6e09a4155473fab6a3dc2310c2bd1a7e09dc33f819d2b6a3ec413b8419059e17ba21acd3f04ee3dcc0ce95b51f5d07ce69f82771ac63e746af8f6f057a0674b0d87e70fda2134417883d119a10d41c58a691f523e6c35c96130c7624248c593e513ea07cc39f86fb2ae910d67ce8f6f033a586c3f3882f10023e7c3d28f9a81a3034421a81290f8a1fbc7a9819d2c361f9c41786208fdf0af40c6867f023a1f4425f8a3f1efe0a9c1678f7104f22ae23e8c19d02a22a4c22f8a968f8b12147b98f5b160e112221ac4851f3a3d5c7b782bd089103463e284850cfe034462e8f5d1eea2e3c22440d18fa20474068865b097e10d47b840d18612059c01c811d1ee61c7c06847d19eb63d4c146819d2b6a3d623e2c7a91f3e3e7432d8f6e8e23121431e82c103de6214051432388f60c8c38887171c3d1ea608e8f568e87047450945ef871606740aa8b1518a62bba194c3290bde02bc69e8743030656447e48fd71f723ff420c964510723c1a3a1cd3d1f923f5c7be819d2c361f9c400882f0f523ee232dc419033a055432d46af86be1224403465ba9be586a315c5ab14a10ca619485ef815e3d2a22ac11d1e6d0ca6057844d1f9211547dc847b00f609e4ada8fe3034a06747fa83291ef911567fe890b147e06940ce84b51fea3df42db8bc4865316dc3d9848e81a3067405b80d08417069452995568013102433f820b20320ca400489dd08aa3cac16790950bca1b1c12d8633218603f421186bb29fe2f22004c20b203242fc84a8f2b0d720af431b8485215e5bdc2fb868b118e233c41787ef27ee00243a14455841642f2194c20b2032425483984851e56430c35d90af2dee17dc19490848417102432d820b01610e3e03f85290be66034532420b8bde082c22a838f202d11562f7820b008611cc33f901f0c6e115424397352dee29142ff84d3204616d4315901b277e120403b86e70a4a402c32688888c57082c2f78455204616d480984232dee17fcb9a901f1b5636a4239867f0b6e135480882cf056e09fc4e58c911846123c21783cd0401115680b820b8bde1abc105838f890e5cd402a8dc6841717bc35785e50d8e096c8d6820b085e1f1433f82cf23821b1c103862b21620694aab85ab071e1fac49681c317ee20642228455134a2e6a357c5ef12ea5bdc2ff8043148a5cd424384730cfe1abc15e87d1277e1b9c29282cf0c9a11c403f892d12251f4615e85ff0bee121c239867f0b6e081c30d87d101c6275c28289ca8fa31ad415e84850cfe123c31a868b119e1fbcb0d81992ff24fb2357c5ef12ea5bdc2ff8043148a5cd4239867f004e1abc9df86e70a4a1f42357c487010616d401385ff08e619fc2db848f040e186c167907f0c9a0b0429f874b0d5d25d684990b5057a42e4841964504fe20e431d45efa03a010c33f90b32e6a5bdc2f782cf1176045c03f8027125a0af4489c9670ffb06943fe48bb890e301402a96f72e6a19fc2db84d5111e009c15e88a7939613e42838505138e244c2fa89d6896317bc01781170962223e10385b70a4617bc53085f93032171c198833d046e0804b6280dd11a1196e32d80b08ffb0674825473982aa1ce232dc4090ffa196c809900f111e1b1c103901b0902405cb7b85f720461aec1949010911f196c8079013150a407a32dc7fd090a196c36382070f8a223cb7b85f7114e22ecaab87e70fda20bc4669301139e423a45dd0c9210e1aec19448a7a0fa29ac83a488f8ffa196c3e286c7040e21e483882bd090a42c485c81a5084625d4b2348798d7642e23e2c6c7040e15ee2429097034a16ac849973509a6020c3c6857b114e1fbc4cc80a28cb7196c43c82bd090a5bdc2fb888f1176434c35d87c494d7555caf689ce8f8b12143e248bb8c6e1ae434588c7109a373a447c2bd090a41e483e86370d721a2c467883f11a618ea43cc65b20e242d415e8291217261c4981465b890a1ff4239867f213641b484984872e6a5bdc26985f70106175c2da865b205621e42db942b0c2a0b3c83f82c1194121e684b955b16b6410a32dc6b70b6a) (ReplayFast.packedGroup 6 0x3f1cafa8fc4823f009c24280970d5a0a2429a8473001200dc08f81a1236e12fc0b289bb038a284c3f0933b000e4d2c46696f7091e567410385f70c6a066435a97210d0d068608f828908e6009c33f81a1091216dc291847103a2053c19585630a7e1c3ca12839683a30a240d080970a6a002408f95df0fba1fd43f088c130be074490081032335074629185b7091211cc33f8083303a31740c296530ef6303c19541a1812e0a2429a800930be047c437811f012e0a2429a80092bbe1f7c40c81a1097e46cc0d295b28343025c14485350012047caef87df10320a74c2f86ad2ce607440d0429da69250cc8da41d1a5e216ac0d2943303c629bc8d741a1823e025c1448535001200dc0e88a132589047e04b82890a6a0024356808b023e3b240d08523053a1f9c3ed95472bbe50c490d827716964cec09e8926853b009c14481a10a4611cc2448471023e1ab4020848509f2486c0ce8bf10145068608f8097051214d400486ad269654cc90d8529231a05fc94581c9022a5cd499d411f812e0a2429a800908e61ab4013808b30be0a7424485b70a4611c453f811f029e054c0b5832b18ba480442880bf2516172ca548135aa1e265a08fc02705120a742918473091211c431b86ad0082025c29a80092bbe1f843ec88c10fca13e408f84b5035a5724a16875716ad047e24295df0fb21f940d087df103218dc03a885327ae1f84466985f258e17542e882070d6a5a2c900819d2caa147c29080a3000e013c161813505f221ac368885d10ae0ddc08f841703c113e6242867f14ca05fc05f8eeb16fa00ba14ec097051214d4004985f0c6e11cc242807509f2053c0a9816b18ba21ec95b85d7053a59d4b3987e10fb212d446088530cc2143c725487b812e292c90044f98512025c29a800930be11cc31b84f9256e19fc43d92f12a66480243dc473071e1cfe24392ec89f3577c3ef88190fc223042eb829d175e198425a84f90a0256cc3ab8821173e069490b4289812e0a2426483210e7e0024815909b0b62047443d8bf31936129410a8c9c90f719fc1698af7094a085457c473f8e7e0a2419086ad0b625acc0b687dd0fbe1fd444688191066150c2a4851510f646dc99d811d01aa5cd40f584d307422f1a43dc16d2d661f7c4198a7685131ab404b8a6d0012426c2d884b90c6e29e484b828910f641b2144c485012e002431b87a5208614bc4d88c5d2ff6224c3f2907f17e655a4144487bac4a21ec3e7907f17e63a5a53cc0970012121403a81a51bba0ae48494a6d8e7e1ab42d884b92d6605b456587df1066150c2878a6d14f2486c99d892713623174c1a92f494f312e40b68a77ac16020a536c4b925ae4d2cc2f89dc8d5b1ab47924a6b894a2be2530c0332d3e1f643ee87e50fea465c9fb4a53897605a408e911d148b0004509c11d1d6d280e08e94632b8123560b292c126764cdc46a967493bb41fc96b92f085a72344169833f065e04aa4ebca690db51a9e05f86a6939f10bc35d8c96937b0af414989912e5e012c5ff49a5890a06945019556932305b420c829314ee5cbc3f087df107a20644c84999960a03124bac4890bd525ae0578fee919f231c46788cd0fb620fcb51964b010d25160ce8e352be2586a496c4891719247e962835b25e1244e1678ace814f3174053876702ea0c2458b86608d5f11dc3574753812e02c20a3c17b017e051c3a98d3891db49fcc2f926491d7020405848d5834a25143ef48bdac7e1f62444ca950a022cfa440c4b9258d0a7e0b5829f0ec228123f7d7bd07ca4d523e2c1770ece605451e406180fe018448f47b98a5e4ef46ea4289aff60a24c04889a853712e414d844c8f4b5bec71a4771999a55123a1c6371b2d1cfe9a1985f25dd1ab67e5985f1f5d10fe21f86ac8ae712242b944578d72115a084c17b02110a6e14d8ae884d3504c134472788d61ee2121ca6904851a3e23a87268cdb122cb1a462188ea59fa2edc4752b1d16ee2988cba8a6f11d42ed443988ea16ea214d16f00fe0564a45807b02a2412c03e81a52015032e0b780ca821301fc08443f592d62ff2179c49708710b9e24288ea83e719b43b8410b892a26f2068c53f0efd01860858060801f121400782e707ea14dc068842903e60bcc0588fa70b465bdc02a84b9159626fcaf58997230907ce0f99276885312145cb43f585ce002482a90610a22121482c821d20ad035e24280750c6e035a173c00f05ce10a405883f501a214dc3638489090a19fcb3c85a105e612e456589bf059e499493982bd0d7632749338927099114de93c8435b0a249a21fac485086a00d429b84b907ea49fc15e8b4907463e543f087df252e20f446688332dee17dc95985af0d761a2c34782f108a21e9c2a045379cca399c9508a9124f110d67278e4d24c200dc548925888533c7c82a800909720b9c00784850cfe10a483286c720b241a415e86bb059e415c64e821d0992145c82e8927137d10a651f905885cf0b9c83143f5897200d431b829d0bae14da191d47517f909267e28fef1b0a360454840d791025892007c3230492034400780d7006e12147c4927f0c6e0a742eb92772dee17dc04186b70cba22e445e88c3111621dc3f186872c4a02243c684b5029e0cac93d432384920b9e226835b24d909a646a978101ed07468ca91991c263844548400f8d8e081c0e89851001d)) (q (ReplayFast.packedGroup 6 0x2eb41b881990e2241fa140c57b0ea5082e759817d097216c402684850cfe5acc0b687d90fbe1f9440c883329a2152428797b32516066405181e701061e6c59987bd0f4e1b1c5ca411f897219fc04b8c5d02de047c8368bf3059e0aa4140871f034104f60d297972be2028a08fcc5d01af5acc3ef88330cde020a026c11f015e035c15e804d023e04f429a8081012e031469e839508320a2403d8a2b1ece196c0b38f7f04160ddc7fb42899a7a19fc04b82cf015e0a2214ec29d06bd0a2669f8277072a025c35785ef1efd04f608f804d12d60aac026813d2322132406b81291ece0a24190c6bb200904f608f804d12d604f4155c0af023d04f606b85b10972251408f804d1efe11dc09e9869072a10044ba8ff6827b047c022804d01ae16c425c89451efe05ec23b809504ee12147d48fbb055611a410e411f809a035c04b811f0a6a0024c28813d0492469a173c6bb0d15092617389ba827b035c04b811f0a6a00245469851009a092490598510a5246340bf81410332586c3f387db286209dc5558fbb1d5204f2124c0d7012e047c29a8009151a013415e824923fe0a3cb9287e1107a494c2118bea849346340cc961b0fce1f6c95e9430823f013406b8097023e092400491d110b6577c173c1c50fb2001cc3e4249809a047c8c884c901ae0af433f80970b620b9c81b811d04910b9e02680d730a229848d3424985ce0b4c124841685cf1194124c6bb21a5047e02680d7012e047c00498512625047e02680d70b6212e44a2811f209e6144905411f8492047c0268097017e0b9c1ca8315136205f47438eb31bd652a429785312d9258e436991bb0de2048c387834906f65ddc52183de85cf12e406b82bd0cfe025c1c5841902de0b3c15788db0341092606b85b10972251408f804d057a121412482e7209e390c72391ff237e5acc0b692c7051e48cc3f08bd30df6174cb7b88cd08a21454289886b0bee23dc348868b0f461daa173c67f012e0b3c33f80d7057a047c2d884b9009a09241ca8eb302fa01fc24288d3055a308c59b8c21093a12840b691bb20f2422c326876f0439092625c80d7057a19fc04b838b083205bc1588d1b059e06866108b37183e039c4728a28823f013406b8b691e61013602680af01ae013404b811f0a6a092404080c5034234f403d86b9057a121433f81291eba04742248f7506ee3f5416785ab15a6129456842498d7218dc15e848508320a547579647107620e40d281a3109a1f94445865f2c9e4f949fb8743121217440278791116617ea0d0cd3d015e34fc13b85350d7218dc24280970d5e06847ba8d731aee3ec40ce964506c255444fa88b90baa1744211851f0a421db20d0c67f012e0b3c35c82bd08323abc2f78c151071047e02680af01ae047c0d084c9057a19fc04b81291ec2047425f89128343047c02680d708ee02bc35c82bd0342242cb0d8fa30fda2fa441e8b82834306640ce81a51ef259747f5411f809a035c35c8637090a16c425c8aeb0f4a047c51f81a1099202bc23b812904921cf4144c5b1023a105a124c1290b621ea420b41a195d619fc057847703422fa47ba89751fa9068623b8045018e01ec7b78fa50d3a3e7c0bd80bf1d661224297874f034211c2026c0d70d7218dc15e8485012e013429a8009006e52b45d582970eaa06ac51c88cf0fc217543a18909107a5b5c39d863b1161013606b86b9057a121433f80970512002401b8297119e013412442898512132406b86b9057a19fc04b85b109721d4c173832108ca0b4c20b811d206a21d481744659936129464e441794d62bda190c0d7057a0b9c25c8a3f15d616c42429029023a05a483896f72e6a17dc2698743118e2e8446442e781ae1ae431b82bd090a00dc14b88cf14c21d0cb4585f715225bdc70e428981ae1ae415e84850cfe025c3a98289001200dc14b88cf009b01343a185f72ded0a2606b8637090a16c425c87a505120b9c820806720a50b9e35c8637057a121401b9851052e233cb458e3115210a2606b811f0b621d4c020832102fa0a244d883150a1e14bc50e82e72e6a1f64b5990b085131ae415e867f012e0b3c46982ad05110c8606b85b10d720af433f8097059e0abc46d8289984e1294611411f8a22119206bc11f01ae02bc7e540d7823e02bc08f80d7051214d40408097018a34f462e80271eb604740b383211f8e0ddc7b9819d02061fd440b871f03c10dde69e847b030615ca190c5350102025c0628d3d18ba0be60b384bf0076284a144c11f03a2047c06b828902d202bc7ad4289890a16c431b80d706421e9408f84c9051202bc161c4771ee604a47ad9869023a31743b3878515f90a2624283210c6e16c43d280af014f0c842648f7302523d6c7ce811d0bae2a7c0c080a681af18dc08f8081090a025c06b82890a6a031469f8d3d04ee317414e80af1f5e1ce47b9429d831211ec69e85232cba02fc2f596110b122e8a144c11f0512047c057811f01ae122423b80450c6e009c242867f1f8a16c43d28f7302f6597405f852f0e9e11c4a0a81a1a376193206bc081012e068406b853508f603141af8be918ba05540578f7281af053c23b80af1f8e3f1428884b902de035c62e97111f3906860408485012e068429a847b018a0d7c5f48c5d015e3f1c7b988051f5d06860d08289897207460578fc4834301d42428637015e) (q (ReplayFast.packedGroup 6 0x35c35d95570fda1fac8cf88cd1146111a09ed851057a06ac35d91aa814301c40268097014200240e88329018a1b1c2f29591054a34f433a85590ab61cd4217871f073d04d603880970012013406281832b210286027813d036e04d405041b782a605948b9413d826a04f40504147b06a317209ec1350cfe025c1678071009e01340a7816b02ca31747ad919b2362601c406972b0b6e09dc04195ef23661e340d28bc11a2e5cd48d740a180e2013c02684852bbe1f643f280a10146001c0d281c5236646c48da86c7040d04d601b8071009e013433f82c123364bbc25f816514264bb497884870b6e59ec5994071826a01c415e804f0a6a132425c85b10cfe025c1678465015e1aec0948acf023a3daa09ac04f0a6a132425c8071057a19fc04b82cf0b62119435d80b1023e04745308acf217201b4b9a8bf930ca0ba4647411fa356614481d40d7a34661448194071897216c40388135015e01c433f8097059e013c29a84c90972047c06b819116a101c633f8097059e013c29a84c9097201c409e82c1015e04a47ad811d159d04f603880af1f5d01c6027807101af14d40b686ce80e3013c29a84c90972047c33f8097059e16c464d8465094a1274058804d01ae11d4013808b090a04f40a3892d0c8e19140418071205636f4849811d2e6a32f456784d90b061bc49e4877919c901c65a885352d664b1c3ef85cf106615243ab87bd0cea01c4647414793ba425c8d9972b04ee254a08fc4b9009e16c41608bf323363ebc4ee96b302da047424487dd0fbe4bb4a9d888d103220cc26981eb0a92268404140d7812e19fc1678535032e164c62e8b5101ae2fca027c04d009e29a408f8147036e0744105819d2c361f9c41780af1f6a0e347e9420b815e3de20dbc081012e26620a3c04f015e12e42d88147128a0af433f8097059e14d408f804d009e29a47ba8f7102c6106413d842f15dd051e027811f0b6212e40578135890a3dcc1558fae823f01340278097021f1b041218a6908fa02bc028848913ad014605f817b008a042453e932304d6051a027c04d0cfe025c08782bd009e0024c288a8d059e01449038475023e480c3be818b0a72070c90485ab034a555c5dc87e7094a1f3208fca8d30a20af40d586bb241d01460878097009e0024026807f017e047c0be96390162010409a852914ca4634c03928b0b6e09ac0e480f306860d1c0288213077a1fba09ac097009a043c027800930a2047c058817d2c723a7c1288134823f02fc04b84750162010408f852902fe201cb08849d0ac5047ec2882bd10564bf4a18841902d606ac98287e10fbe1ad402a883d10321ba408f82ea826b010403f9851260a249cb7b89fd2e69047e2d087be809f043c02685b109722514027811f026a3c7482081b7207e0c54a7f904c836f16c425c89450c7a3c7415e84852602411c41796f7118e17dc1739052826b013423a811f009e14d408782bd012e01fc05f817d2c721d4c02094a9036e082c29783f9125a2eb494589b106e218d40cc81b52c361f9c41782810e2209d46da81ed02690a066dc81212dee10520dbc5b1134a06dc269863d2e6a420a105c485210e3704128907504f20874bd795b4836f121403a951b2aad047e027810f0b6212e44a282bd090a6144b59816d0fc21f643ef88cd0fca20ccb0d94d10332114428797b31ee24814b7b920f0bee0b9a027c10f0b6212e44a28535057a19fc04b804f23da065408f904508320b3c2178b4e823f16c425c894530a23dc490180411379013e2d8810f057a19fc04b82cf009e047c2528669085e324208fcfdd0cd2273a027c04d08ea043c06380bf009e19fc04b82cf0ea6047c10584890a5e1acc15e807f125a0a043228041097210640b78289034209ec841867f2dee5494307908f085e06da144c07f08ea24b433280bf041a10bc43c8c96841b010402a820d00de10bc0738c8e850312e41548281124e4282140c41902de068414689a2823f16c408f420b821e031c05f804f0cfe025c167807f09720af42428075210e3f5431e827b083205bcb10850f0416068429a804d0cca16e423a86e92161082e02684751dae42c208fc401134a0ae4850404f89720af4026867f012e00dcc2896b302da1f843ec87df258e20f43f2883327ee586ca68804f0332143c0a68371023e3f74334842f059e4bfc0dbc6bb0d8e325a08fc419052606dc18782ea821f013404b87530082047c0048281021e11d4144877d031614e40e1820b05460c541c48695266628741f1837d1d461b72105c20b2a66247a144c48525de4854160819d117a551a087c08b012e02fc0be94a9021e3afc1288288821f11d40be8529231a601c3be928b0b6e020c08784312f4212940ff4289a5de0d6c9614281812e047c00487530082013433f8c5d306a0a0416792ef240254cc97892ed0b6e300c45d4281812e047c0048c5d306a013423a92ef0e7e201a08fc4b90b621d4c026811f05020a240b68acb258e035c90c85cf125e3172144c48505110aae31e87a48503047c29a87530116013414082510da63a1a140c67f012e013416784750972009c2428c5d02de035c5f9813d212e12243238083085e1c7c3b18c8f169e1e5464c411f897216c4242811f05020a2682189e30f490a0625c85b11596082e8fc835b2401047e05f811f02fa082c836828107f2) (ReplayFast.packedGroup 6 0x4ba4b77814b080e239a03ac0751e4a01d400782bd21390c3e2db847300fe05fc8c68a65125a4b8c2b981b506fe52641cb42eb88e6062c5ac94490a710b9e1618b0a839311cc245807f0a5205fc05f918d14ca4a2c27d81c906fe09ac1a38c3701ee1e0441042c38916277a160ca4b026902862db8473091601fc05041d1823a3c6a053c075001e029c84e800f036f02bc7e640a780ea0b040e880a7019301d405782c0814f16c403a82c11f9611dc0538fc31f92180c97494bb0d8a21c4269804b2dea3f1c064858501061aacb2e875f05663ebc7b98ed12ea23e745f4871e814f01d41608fcb097216c409484c9036e3d6c0b48a9f011e17b455f82c30ca6029a160cf25057b299c84942a9945e42ba150d0712d1a1132146d0b92d1a433a105c00f1fe1035e24a86da80eb01d406b9351001e4d5cb46933a81af01d47e540a18e8a14a403f8c3725c501d600780d7004e01d423980a12a8e54cc3ee87df0fea2064081820b26924d4c99c822d891216dc28d96f70d26129a105c473001e08b42db82072976020c99e91b90b6a5bdc0208b9f0bfe0fcc38e40a181ae01d4007820b26a6122c2398027012e4ce490c96f70a5211c4349820701424d2461691b48417035c03a828d04165a343628083040e003c04b9213045a30b43c791af14963172105c28d001e487499e80d700ea14a40078ecf08e6009c0458037090e5bdcb9a8ed70bfe18d404182a10b6e081c26a86b504020a7c10542a181ae01d4239800f012e4d341c78c2d23710a3606b8075012e003c14686c5040e5a345df921311aa59cc37c91ae851b48749659673097e4cf48dc8487124e556a03ac00f00ea054caa387df1066588c531933480eb0a349a0800f054207f42d896b3097206fc03a87df24324d2415491b4854350a41508a63055705b4440428d851a5a3415081fd001e484c99a85b12d6612e40df80750fbe08b48d782a9906614bc4d8831c85434cd414092c0851b003c9a285b12d6612e40df935315961f7cb39822d243a20cc5df80750a5e5fec8dc828993623172140c4b92ce509267fc8c2d1ed1090e22588df0135082e0c28c5c83ef3d842db8f62836f04747ad41aba8ca021a0b0cccb0995051e08e8f68826b11cc40340d781021d4a050c487040e556a03ac16d0b6204744dd84bb0fee1f7c40c883303d6078c5d2960b0a920d343a081a3084d01c60ce8a5b102a2e7a027d3ff2e5d013629a85b1032e078c1e08ef2805316c43e2400f812e013401484090102003c027807100ea61441d187d90fca4fdc025926d012e102421a882724cd01d604b804d005223ac2044071809a025c01484090102003c027807124f249dc24380552e6a371c93e407196ca3e22027c04d012e00a4204804f00e201d41d192971cc6397c52f4075857a1214b7b85f730a20e8c3f088cd0e8649ba038c04d012e00a44768408809f3e246ab8d5b1f2a297c1d14029809e02bc014804d1eaa12ec7c482bd00e214d433f809709923e4c36382cf193a1aec7cc407180e202bc02740718cfe025c167804f005214d40268f891f2a3e1c7aa8071057a1ae413f84bb0992327461082a11f263e2c1fb8767193d01c60268f951f121ae40148c18809f00a40268097001e01c40508075009e4174b9a9063018b1b1c12d8875235a0434bdd4075814201c433f8097059e013400780290a6a121403a918720b249940b984bb0c7a0b042648b51032e0644afa927b24ee271c23a84890c8e0a8c72d808b008632f42f081f704b649f2050c071009a025c0078f89009e3c7a038c67f012e0b3c02680290a6a01c415e80c5204e419425d86b9099241a42d78464805300a4057802901ae29a4050804d090a025c7c38f8b021e119c4df40d7805202bc0148477014201347ca8f870d72591425c88b9180e5bac5f48f8a8053028429a804d090a025c0078029009e3c7c82b84b901ae26fc233905b062a53fc83140d7809a3c7c04b800f01ae418a08fc48700aa2f8206bcdaf1b62094482d827b20ba179412d86c70c661ca402a9735180621d44cb84d30b42046c0f6850d115220d4448404f809a2d24c288f8709720e8c06f87dd24ce173c44684872e6a49b4b3d84d30d8e096c43a85a12a5a18ca014c67f012e0b3c026800f0092028415e8535090a03148328f1f20ae1b3431b86b90972013c18a8029137e145cb148fd90b9e07b4b079062805301340508097018a419436690571e3e00a4007404fa0ca1b341578399009e3082014c6b91b620af424283612c8a173c45c883920c65bac92d82f104b6416c3ab841102fa0c541ef837b00510316c28926f1caa394401b8a90814301347c480af009a3e242428097001e416493280a1137e058462e831530be49fca7f927c814301349329059012e003c7c48e5b011614d40388251028d01c6026926520b2617c93f404fa82a1e1c615404d8cfe025c026804f00e2028415e80d701020b3c08f8329018a1b1c2f29591054a34f433a80af0ab2156c334842f0252324464784fd1599047e09a80d701420af4038804f090a047c224820a826b035c04080a1057a01c4027867f012e04d426482cf023e047425f8acf027b02bc094411f815e3d8206bc0a100e2013c04b800930a22a341249171014201c404b80090492614415e804f009a3d648d0813d233a601c2d085b7023e)))) (q (q (ReplayFast.packedGroup 6 0x1dd40c58041297a51cc0e0833b068602f40918c37059603cc18a840304c20b8a148c4730b4252ec2d5938e83af052c15e80970142062c239848b0522148c2db81ad0a720c9c2618775051a1e5c21a8597090a2074a4c8a2d03ad10d624584730142062c02081c1086a02f409188d3062a03ca242c4c30a4601042cb8973153615b461b44358eea062c02094bd03820cec05e8123186e03cc4d7831508050a4603a814b057a025c050818b0082070c24a8ea3086a09dc14b829121661b14838831504b6177c9a786952f62005cbd585e7116d10d60a58041031601d415e8495012e02840e1843508e612143628425033a054c85c86bd17b213d427384f315662f5c39b8bde884b025c0e19047246e108c35e84692d722f445ec82b309e6109497c8bde890b052c15e8435090a052c04b80a1057a48c2242c15321650af604b80a103160104b7b973500aa5a343928609057a111c0e187e9055a234caf5802f1f9e259221ac097029602840c58473091601d421a8485052e09fc26585230b6e06b429c8327129e1dd46db8c368997052c0208097038612543fe9047163a13d452890b0890b052c21a80970142062c24282690b6e1eea134c14b008201d404b81c304d2125626d97eb2fb1121603a814b086a062c239848b16b2121429185b70a720a345a0894f073a1e5c2b8843316de2d4c1708b86890b052c18a8075086a025c050818b0082070c50e826984d21b14242819d163a2c8427a86bd14a24e52242c0970386411c2248469834a48ba224cb1d09ea06aa134c0970386052c7e78b1d04d213cc5914435812e02840c580412dee5cd4b4687250c120af4223870b0869111e239853909aa081c0189448886b062c04b81c31f9e0ab458942bd83160c5450e820700620baa050c48b0a5260b40e482bd0141109e41d82ee87d705ec05f83c7076e03cc1f58d38882b1d9c8df4407967a314c58944058fa622544fc43c59d4645149b242578082048c12b95850789049602a80bf008214c40928a7c880301fcafd43f7837e5cba1f1d6c30896306a1e0ca9f03023f521c8d48d2eca05321bbc5b70a46122c35194432e3d0c76239832b284614e2146c5b70a4652e4b8f41f7840e16dc1be84732dee0dfc34b851b09e25c7c1c894bd12420c3442141b792e213cc4be414b80ea0c74146814b1ece3d847b580671eb1052e0db8477051a0c7403a85351ece3d7c7b28f6b25d21b14a5d814b0b6a134c103824f03ee3d4c31a848300ed0c760db8075023a12fc1468129063a132423b848b06ee1b14a5d85a107823fbc7f2816914a617b430192e910e22a7c7fb8f7f0b0a15f42c1801d0302053420286aa878311dca5d85a1023a12fc3628af90d7a0f047f985ed1f050f0608e84bf0d8a2be435e8477297616847f98169071231ac54f4377823a3fb47fe85b102d217b420b8389153e3df435e8c6a863b0a3409484bf023a06dc03a809709160ddc3628207063a3f948028ff70c060b0c21181a51a122bb45218aae863b1b1410384bf0076047404b814b03860f041618f77063a3f821e0caf9155e1af40ce8f8282971b1410380970306052c7f08fe91f66069421186bd2aa10dde146811d00ea3ff480084230b6a1af41bb8f7d033a040c9be81e886ef3ff40db807506ee3fd4b028fb887131064a50428d815e06de03a8097036e0a34058838907825a348e491c525ce47321e0d1db239e4b9c8ef4389977a40d2146c0970162047403a83892d1a0a340b289bb038a1f843ec87df001a001c3e787e510322a1c9ce968d052e558c987428d87125a340db8075055242d4146806721050e66b4682a914a642c21c4c11d036e01d41c48165137607143f087d90fbe003400387cf0fca206454393b9052e558c98892e7263d0e260db807505520e24865438d88461d7c7244389a112019c14641b7812e02c40db807507120df481a8037234a476c13e8317056a1f8441e863b23bd0e260db838906fb11cc1be4389823a06dc03a8097071226ec0e287e10fb2003400380b70f9e1f94103838d26120e3e13e9562871b16dc23996f72e6a0dfc34b851b09e25c7ca37924f0722108c48c4389836e01d423985b721120ad485996f70dd20dfc3049697114e146a1bfd6f70d261ba20dbc097016201d40db83892d1a0dfc8e3902f2a6645d21c4c38923aa40d4a99917a871300ec25f838d14260e240b2815109a65cd4823438da48602dc0e290c4871312fc01d85ab0906284cbf78165209906de03a81b72d1a0dfc1c491c686ff0dfc9c890b1260e4e5414b9431056a16fa1bfc4bf0076284c0b28483210642d4146827f08461af434041b780ea06dc1bf91d50713120c8cf91c9183640ba1bfc1b7091601fc239852908e201d404b96f7014e1a840c288db055e19a42178c1f056a46920dbc48b00ea025c25f81b7271e122c03f84730a5211c4b7b80a70d26061437488db055e19a42178555188106de25f803b012e284c0a781652166029eb9a96ef0fd257fc4734075801e01d405381b6857b16dc53f40c98b6e1cc2053c2bd014e01d423d80c906fb16dca5d40c981923f221bbc183025211ec2db832b0a721c3c397942516010af603a80c9014e0af40c48fc906b70b9c7e142bd81923d6c01d84bf057a3f1c7b9831d82a2284a15ec0c900ea029c04b81831f923f0c0a5c48b0922) (ReplayFast.packedGroup 6 0x4e8c85f85ab034a061e4c09463286102f60a5804900c201d404b80bd08ee02bc02881f904fe0ad40c38269297609842d081451faa04ec7bd42699fc2069424180a30fce20047e893771eed098623b809700a207e413f818705ce52ec0c485a11fd63f4c9b78f7883f33dc47db8fb10393067452c41879fea0ad431c843f1ef90146357817b00a2266a05ec75300c201d405e818703f22a040e4972f037e4c1a11cd72f037e3f520fcc48b2e6a5a3426981c927de4c5a0e4d087142e42020c3c18725ca5cd4773818725ca5cd418180bd0296012403080970be607e412d82af2f55061e05e8187260a01d40308a810296025c0e481c30cd210bc1578ba9033a48120fcc061210648c49c7838525f5061e05e806100ea5a3446d82af26220326030814b00ea025c0e480c8817b052c024806100ea0ad405e85b1028a3f543b38187237e42c20c3c0552d1a26448624145856a06942418511014654f43f34109883205bc2178b3c817b018403a82af056a09fc245814b012e02f40a7814508e6042409a833706720a140e189fa828b0514b468186828b0aa460d8483274104260308075055e0ad413f814b012e0724084968d0d8a52ec2d08669085e027462386bd246d04260308075055e09fc064c097038619a42178fcf175102f60308075055e0ad413f8097017a0c14180833b066e0ce4142814513f502f60a5806100ea0abc34a827f0092122c04b80bd08b2116c2398a4901925a3412d84352516545c13596c4817b052c0248075017a5a340848187a15e306c241938482131b14b46806100ea0abc13f814b012e072424a81c30cd210bc212819d175102f60a5806100ea0abc34a827f017a03269c3809704c247b40e18fcf162502f60308075055e0ad413f814b012e072405e8291242209a205ec0492dee5cd43928609143a0c6c334842f2a0e307c4d586a11dad018603a814b017a032403081090b62061c0228477012a02bc5f48fbb056a3ff40fc8f7f2ea2108c80241f9817e0fe45d684f1077a06d43a7864901e616747f2865526c1042623b80af17d204242d884b903f23dc47cd88991c6907e625c8067007a3eb2084c187008a11dc04a80af17d202fc1fc8bad09e20dc41de81990c6a1924a6a80f3096a54ac0fd846f009604247cd85090d7a3efa084c2b52c6e506a030c4db019214d405e814b030e011423b809504ee02bc5f4807500c212e4084848505ce08e2084cf711ef613e47b74061830e011423b8095015e2fa404b80bf07d6042453e8531264654ac18f826b05965ddc1de94d52376131c0fd871300c24d84a1481f9056a3ee20fccbbb1926073c5aa40c9817a052c0c38045015e25440fc80c91fde052c05e8045030e02bc4a881f9019211dc5f480751f463ed470a86bd1fe507e60fc84db817a052c0c380af1fca100e1738ffc83f302f40a58187008a11dc04a8277015e01d40fc840305ce3ddc242cfb30c720ad47f0843f890614749989618880707e405e814b030e11dc5f48075015e011423b809504ee3df411ccff51f721134241851d140d07e605e814b030e011423b8095015e2fa404b80bf014204242988a7d264654ac18f826b2eee0ef4a6a91bb098e07ec389806126c23fb205ec097016202f403a81f90472100c2d884cb24664b9c91b4403817a08e40b681f9029601042d88535012e02fc0be96392952100c362843f0a5e2eb44d8928b033206d44e285c92a065b1408d81aa887f052c05e81f9047205f404b963908061b140b68535138a136c2e482ad010e2d140df91bf0556195c9c84403817e05f4a54807f02da01042d88535012e0a842978bad13624a2c0cc85c9055a256c0d58b41023612944e296c4854312e496b938e847307e405e8075047242d4823819d057a42e211cc14b008202f429a848b012e01fc05f817d2c7252a420186c5054214bc5d689b1251606d44e2950304720d2421f86051c46192424242a188061b140a5817d012e58e40fc80bd0a6a12e44e284db21620a8484190b509f358942b3887289b7096c2ef89b11d0e5dcc38485e70c65100e85981f9817a16c429a814b00ea025c02a968d00be075c0fc84032496132e25c8aca880705b402085b10a6a0a5c04387df1066100c0ce80712b7238d408d80b3096a01bc376897f01f1100e973924e83f3025c0a580bd0a6a075cb46807503f2413215ec15729ce095e44a892a83f3055c0ce968d2c46227440d892b219d075e02f848b180a5cd405f817d2c7252a412b8261069206ec5d640bd812e02c40eb80bd274e5a349c440bd82960af485a80970296028405e837d03f248ca05ec097029602840c58473091601d420185230b6e02f2201d24b03f354cc9c841d780ea075c0fc8403055252b43ec87e10f9e0a5c91682192c2a4c1221ad0af270a54cc916440383f2075c03a82a92d1a0a5ca5687e10fb248ec3e782192c2a4c420fcc1d7029601d404b80bf02fa58e4a5484030a5e2eb44d8928b036a10d49c386c5138a543c1a49503132e181471181f9090b317c3164435adee1c944d6440382fa02fca5480972c72098485793850906306c982426180825bdcb9a87250c16044426e83490a624a2a0ebc48b029601d404b84730316028415e81d70b4252ec1488523017b06b429c832709861dd41468797017a165c40e9499067628b450a8c36817b)) (q (ReplayFast.packedGroup 6 0x11cc2448523035a14e419384c306f60d94058437b8a4616dc2448b67051a55cca4c43658a4616dc24484730a722d9cb7b86e9088e17fc36441db848605240c5805100ea003c04b82c103b6108c0f490d4860b4944a9993b283d34954a9993b683b7070c58c8365061e07a40a981db179e1294182925486cb43440a9925083d30c3c14b8153248e16aca18946303d10c3e86385ab179e129486a83058d7a2f42121c149031611cc04b8a65231a090c1dd94730a722fda121c1491d6601fc2398051012e090c496830f0c9a171cb7b80b08487014403a809702920b3c0c5852925164634239800f14962e741358bf70b920ab408a97a104860a6421181d9264a0ad459b4299988613dc6244243812e0b3c55e8ab90297108c4ec414980a201d400781a302920144007814b048643420a5c00f00a2052414d811d0296104403a830314ba09a63ef881903c22a1c0ce83928293052c239805100ea003c2948185145a4be49e48187029204740d1d1a9013640e460d91e0830f0614294847304d1052651681850a5214d41c5809727c6290c0a4878906f60edc1dd83b508620d944da85c9158a2a9c5638ac90dea068c259414b80a201d40078097030e43448f0814b048727b4928414ba3c2047486881650296108c9dd418780a201d40078187060a0a6403a842300a2003c08e838507220a5c4dd80330fb21f743f287f50726067412188dd2b46028c22884b505c256821c9c00f24a90e46028800f21a90e16007805106ee0e0e61689ed248d0dde007829b023a414431590c6860b014403a800f0532061c0288075001e047414d830313761f7c40c8a8703c2067492a4303801e0a6c08e9051033a078440a881310021f944878a88858306740d29246853705940a89050830f11cc0288075001e14a40c28299030e108c86a8c2d04d24eda14cc09b20720a4660d91a8830f0614294847300a201d404b811d02960594058818704d312240fcc5b71825061e028800f012e42dc24380a68297061454e80b11c5e01b4169812b0ed20dbc25281f8817b011405f83fd02f6542a033c16f0b62047425d838880c312e401e405180c210bc05e80af00a2018423b814b01ae01d433481870f0a058c0df806719ea52ec1f44067837e1e14334847700f612940338fe91fbe09a45458cfd05b61af404e8f7e84d31c1c3ea4067837e19a4245826104d2180c35582b3013a3dfc7bc8f7100ce3e0a134c785200207fcbc0941319ca14041f48af284c3161c2c1869f0881061e23b807b031215ca084c07f29d206544a140bd80a201840a58075012e02f4030842f00ea01840848473094219a446d82af188a16d42d8938c8213025c0588061085e04240288061029601d404b866904d2346c15882611892061cba089ab0e8a1e146258041091602fc29786b305221b146238299072a0894377838315ea0f1419784df0b3d0a6638386bd27190a46a09978101f109a6134819523da0a1646d949284d302fc29788db055e0984624829901fa1b1412d9333188e2f9c1c8864084c313cc27f850b1886310440e8abc82130144030814b00ea032446d82af085e19a42db80971356311428d85b506ee2b8c60f40bd817a042468d82b101625bdc02a8669085e26540c3c19523da2cf2084c109030e02c20dfc5b50b623fca0c3c45d2dee5cd402a98330e4a182c26c8a5706921e5c22d845908ba122c2fc84a107264cb2084c0bd030e02c41ca841900925bdcb9a80552d1a1c9430584d914ae0c343c2842f277204240ca91ed30b254bc3da4187817a02c4b7b80552d1a295c18687850cd210bc0c38fdd052a0abc0df41f996ea14145b741bf9fba1e1462587672755061e2da86bd021206548f68b6f094a2dca084c4f111b60abc34f8bee817b236c1578669016216dc239837f0a3610bc4d5405180a201840a58075017a02bc0848fd51fee3e9414a8bb31fd63f840c482e71fe9042605e80af00c2052c03a85ab034a04241ca87cb1efe3f940bd8402821306942d580bd015e01840a58075012e04247e88a170f963f7c1af8f76821316ac02880bd015e052c0228061091601d40848187142e09820c3cfd31f3e12e4b12977f10e504260d2809703120d7c1738fd70f963df205ec0510ea601d403082b11a3602f4084939100c2052c03a8097050a07e406481c3037d042603080bd072a01d41588d1b09165cd4b4692e504d102f603a80610562346c05e8291030e3f5420c90b102d6021c3f087df10ce20649c285b10ece042421696ed075e143c0cc9812830f16ac0d2829b07ee061c9ae429ba15e285c8504291817a01d403082b11a36052c04b84730192070c0df8fd5083242c40b580870fbe20649c786c5297610bc2d08c4713f21af492441bf834a19a44c140c988e6122c40340bd80ea01841588d1b09165cd4b4692e5019202f47ea93a102de0a6a05ec4d32d1a16ac0d280bd142e4fbc85340bda6d2061c154405180c202f41ca814b009201d404b81bf015e3fdc02885ab034a1f2c7bf41bf80c202f41ca8075037e3fdc5278f30850b2a041fb90b483f30e540fc8aab215d06fe1428061072a01d446d82af052207e485a9391261606fc404429180ea01841ca84190916052c04b82c1038610bc5848ba8850b01841ca848b00ea5cd4b4692e511b60abc134c0c903f216c44ce93b083f3) (q (ReplayFast.packedGroup 6 0x2aac4248071010e04743ef91c323ae20644c6403f802a014403a800f207242ac863811d02ce10644a08e1a805700540288075001e046c01f85350b6208c486883952faa2aac015972e846316c429a811b04622aac1eb972f25ce1f7c40c81eb08323f72118c5b1215605bc25c8388828742ac50b90c6807f046c00a805100ea003c04b803f0246018c86083b726da0f5c20c80870fbe20640f581e10b420c140cc84890f71018e239852902fe29945ce928b110a14e201fc01500a201d4007809705a6008401f81970b2605248e9403f80ea0054010809700a20b4c03f800f08e601a4031806d007e16dc49682070c6a1ad415787470b6a08c4555884905b2050c9dd80870fc21f7446088770cba197c2e787572b92576400b822505ad050e03f8eeb02850b5e8e190ad25a908c600790d12156106414a8a83183d00fe03a80150042046c028800f012e282c01f8231057b16ac2da93b6846300540288075155601c600788490356021c0d287df23ae3f5440c872c807f003c86890ab218e10640d2830e802b014403a800f002a00fc03880af041607640ce9003057a0e020ecc00f1f0101c601f801500a201d400781d90b6208c416b807105b609f414b932085b7145c280892285af003c92892e724a908c6007807500a2005401f81d921a241440ce82bd21a90866b11905083b34eb486083b7247e5adc3f087d90f9e0864b0a9314839f073c0ab816d20a1073ebf090c081870ad49868a412632121cbbf409582da06aa01fc0c3002a02fc0be803f08ee011404a81cf01e60ef453e8f02839f030c01f804502fa11dc04a8eb300fe005402881cf07f224b41de864d237653520e7c075007e11dc061817d17d202bca95831f2646025c022809507d601441678015001e0c14135814b0b721eb45dc81cf1921052e3b484a516de2d4c16e8b30807f025c05880c3007e37ac04b817d017e00540288075001e010407a80f3096a0b3c15685c904620fe41da814b13e60d5c0b68a831572076460f414b812e0b3c59b814b167908c60288075012e0b3c0078305046216e46114231801e0ad45418a4107ee4c6201fc0970162030c09180bf02fa52a402080972c723acc03f801500a201d4007803f096a1b4c8dd82d70a5e0b3c94589b106920ab42e4864d046224b416d89f309420d5c2d8816d1506308a1abd3ad2ce6430216dcb37165217e459d42d7896a003ca08973507264e2c0eed2d7272500fe061804102fa02fc03f801500a201d404b8e8701f600fc16b83f9077a0efc16785c905b2018c03689971dd624b425087470a7607745208c1e85b32cf459b806d05ba2ca216bc0c302fa0054028800f012e0c1451d850f0a624efcb9a8393034605b415584b9237e2f4c32c939a8347003c9c5413d96f62dac59784a505d22dfa061c01500a2003c0618003027a474c04d917f0b62067428b8157133e078c0578146827b003c02880150186000c08e813d015e057404b84c9097e05840478abf03462b3c22f8aaf033a3e020d1c38b00ea003c15a82d905b60b5c5768417156e0ee42da871915c21ac457f413d802a030c09e800282bb05a40a8923e8007014403a800f02ba474c04d91e1207245fc14b800282bb0144007815d032201d404b811d028a05862648ada828b05740c880b105a6052451693c8818700540288075001e01fc0a280c308ee06044968161015e051c0948f69097e025c1678a9f159e05a452040c380a201d400781a3018600540288075001e025c1ab835c876f4eb414b90c086af07e408e84c9097e2a7c1e883c907720f3457e8ad915c22afc48982db06ae105c43085b50b6223ec9b5435d80a200540618075023a025c26484bf15da244c17084170b622902061c05100ea003c0d1800f00ea014400a81450252025c16980c3099201b41ae84bf0722108c00793af21aa4eec1f1932486bb16d42d893ae81870d749e480c3099d052626484bf16a22dac16e806d165d051600a805100ea003c0a48181015e051c09483b723a647848eb814523510ede04b82cf001e3fc40b48a5313ce2a5a0a4c051002a01d4007814903f204740078305097e0edc52295ae876f003c9d990c7274a0f8c98c4391981a323c66f82df094a3382182c5ab0b624e920fcc85902d243020a4c00f23a6478481c91d7052e0fda00ac05100ea003c04b8473029201ec69e818d015e00540228d3f12a20b3c0fc83050912148c2db81ad0a7211c419384c3079e51241c085c3084616d46778c91056a4c842eb92be860b025c0a4801503f2014403a8045059e34fc0c680af001e070c1608381060a28b41e393c7143a076c55484f5176d0e060079006860b025c167842303b62ed20fccd3f031a11cc71d8a6506be13141c08538802b05240c6847300a2005424481878a4607e200ac015029206340578129001e01440a38d3d00ea025c0e182c115260c14556856b154a061c2da8ab1094a2acc35e82df23c21f4492843058846061e8f2815124a9005602881870292063404b8305145a290c6f08789076e0054b65430580ea003c0288149015e051c0948243812e0b3c00781db159a108c80341db801e1eb20a4c05100ea003c04b81490316090c1c281c30582076c51680b107225cd41c98305052e07a42da844902a648d21c9c00f216d0e4602084dd143a00fcbec43858316) (ReplayFast.packedGroup 6 0x143c0d2807080eb000c0578feb0b560694016881313263d8200ac0010006190c23a807f091611c42878439002a05bc03a80a31c523cb2092c4911fe9028e00184390c8611d403f848b08e2143c000801502de38a4001807521625a34862407582de06942d88071a9a200b444940158002000c321847500fe122c23885290a1e10e400a8feb0b56069401687d91e5605acaef4015800610e4321847500fe122c238850f0a52000403893850872190c23a807f091611c4294801480e3000c2d581a5055205ac01687d92bbd00b624186c30fca221c051857905661e2c33640018006025c000810f0ea600b400080030c8611d403f848b08e214a421c809700e23f540eb8051054242c2038c02d0002000c321847500fe122c238843900e201d451890a080eb14a4287848b2efe0494449814f29a101c6001864308ea01fc24584710a5210e404b81d700a20a84859405188ea16e4a5d402d8ea60004001864308ea01fc24584710a5210e404b802d1faa075c9c2402d8002000c321847500fe122c2388529005a01449ae968d26d1014624181a50006190c23a807f091611c4294809703ae42bc98282b504fa5164051402d80023174001864308ea01fc24584710a52025c0eb9334800300b402880010252000c321847500fe122c238852908721324038811d02d2294c25d83c080e300b400080030c8611d403f848b08e214c429986c32d8e352c7ae82a706463d92028c02d0002000c321847500fe122c2388529012e3f4c321847500fe122c23885290a6214cc36196c7054e60c41918fec805b1d4c000c0030c8611d403f848b08e214a42878439015e000401680511ce240ca028c5b12d860e64862402d94a600b481796a925ad00b6245968d2e6a134c9f79034800300049c28015ad1a4e82000c001238a5a348e74001800205941544001823a120c0d285ab2866241c4098001110e284c2ba82b92d51000e007807500a20054001802d0286077c20c8071041616c40f0925114665d420f0c5b1001e10147c041df801e02bc7ed4143800611dc00a81df02f6050c24486a6828701c403a8143005a0144007820b2006003c50b8ff883bf01c4028800f1ed20144038800f2006050c03a8051005a01c400780671fe100b6001801500a201d4007807103be00b40f08d3f04ee08be04b82cf08323e047de82b50bdd078603a805100e2077c00a802d0832003c0a3800f20063e040ce815503c2205435f8fbc83bf000c23b807b002a060c2b98071000600540288075001e025c1af81470252050c20c81df02ce3da20efc1832db1050e007807100a200547ed4071815e000e04b8003016100b60078fda8057003c7994003802a014403a800f005601c40a1822f00064eb492885b1033a296c40a89f8800701d40078051002a00ac0388143155608bc20c8003008206548f68097010e1f843ef883d103208c42d8923f2716067402a840703c2077c158811b10ea00b2118c00f13f2105491f422fa6da48ac2d884ca8287003c86890c120a242ac2d8840480e300ac00a805100ea003c23980710b6e08bc0208143155608c420c816b04d249440ce95470fc21f7c9cd883d1032015437489f905ae0782134c16b083209a4283829085af1ad40ef429182d6021c3ef88190fc2227c20c800f13f2079c0cc971f24aa1e2c3e4426984d2021a118c00f24560e540ce81532d6e1f7c40c86692fae3f720a1c00f20a242ac0a1841902aa2a0c04e422f80ea014400a802b00e208bc555800f1092063c19584b50522021c3ef881905ae16d4291823085af003c4fc872d22fd0a468e1922b072a047452e80330fba08e63fa95a2845f003c855903908320c0a038c02b002a014403a800f058201c455581c9083205aca588086839348aca998fd480e3003c82890ab0392431a01fc00f06ee40e2015c01500a201d4007802b007e14bc038822f017e08e455583d705224eb41ca972f0fc21f7c433881901964eea148c00f04722aac2978489010e1f843ef87cf10ce2064148841905ae06640dd81b503ce16842d8938b14fe3c24744811e85af003c6ea837128360ebc3b393148523003c9b682ab0bae4d8c9bd887525a908e686890c1215616c43b3829502de5c6c0b7841911362274433881b075e2f34b76422f845e2aac11c93ad23c20e542d8972f28c61cb211cc593032e021c3f087df10ce206411c82910b62474c15ec11d02c10a4620c85930e5a52548e981990ece47745734239a6da4b9c7ee422fa1a243048558067207101c601f8489002a11cc4038075002a003c028802b007e01c45558849045e478408e803301121f7c40c8a87277508be007801500a201d4015803f00e22aac297822f0b6a08c68f2848910923f7420c80870fbe20642db811d03c206642cb831d1092021c3ef8819023a07840cc971f038a02cc57a856e845f003c4248aab010e1f7c40c822f0832386c04d8290845f16dc8e1811d045d01c62448473100e40e408e8071028716d486a4071a1a242ac14a85b7045d00fe00a805100ea003c01f807115560f5c0a18231275a0fdc9d94231801e0c1404387df103220cca4a81a5274a12e4bfd4143801e08e49b64071a1a2050c860403f8056005404b803f008202fc0bf918d173a1c0c0798bf7022655ec277806e807f014400782bd002a014403a800f007e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0cb63867328ea0cec1968337013604ac215871f0ffd05263a980030696000c03180010322086c0a180971762052459a81610992122c23a86c30c860e744a384710b0e15f42c0866d18a25cd4165833f065e04ac99c836b0ffe0674211924e82c3000c04b800102862ec4031821b032211d436186430ce602c40a4c4c908ea1b0c321834b0916251c23885870afa1aa4b9a86ca8287018c00181258b720d2a090d735022e5bda031c0630ea5030e321848b0d865b1c23a8471146e4b4a051c5570695018e00186c300c616442db8ed480c7000c321848b0d8611d400080970386018c0c780c3085e1c7c0518471021e52ec2ab81138c422ad4339410f8a4e122c23a86c30c860064339854d0695006600c88f88187063c04b81c30c86122c36196c708ea5a34b9a96f70dd24b943048bb1085e1c7c05184710aae1334a7e85251372541cabc93bf2d0a2b5c0ff903b230254cc8ec40a3928610a44b64063812e00040e18003091611d436186430efa0c94339800500c652ec2f180a30a9e0f34238801b0026030c03783a51265030ebf5979d036e24c40ce92368147000c23a8097000a018c24586430d861df433985cf0002070cb63895f01364b4c2388565296612d40db8429258e1ff204dc2ff06020cb419b843107bd018e32186c3064a0a8c23a877d0ce6122c48840198f3a1c9c19e9456800b190c3618325054611d43be86732d1a5cd4b7b805f0dd218242f886d92d0a1374673866c800300140018097021e000400780630252051c00c84c9012e0b3c7de8fcd2c860ad456740758972474a00cc003000a11f403f8019125a16dc3d940198002018c00c800f0002018c0028129028e060c24396ef012e0b3c0078fcd1ff2076c12181a514862aa2031c0af000900ae00790cc800b025c00280b08033003c7f340158a5201fc23883e50481001e015800f04910016000800f002a001424384890726068c25c81dc800b00540008003000a001c00c800308ea14bc1c586b3029e0104000800f00c6577c3ef883300ea16c425c866f273e020c9928055056a264203ac00308ea14bc1c586b3029e577c3ef88190002003c9c584750a5e0e2c359814f023e4d14493967b10ea106456a4063800611d4297838b0d66000400790c1097242dc007800100fe42340a7838b017e025c84e82cf124e106413d8a83041a068200cc00f003201fc23a892d0c6a14bc03185b109725acc0b687df13e2206441985490eae01d49b1933d273e5ecc0cc892a80eb14bc03f97352dee0154c19811f09b2265c36389272cf63a2401088750b060ff49458fdd134e3392031cf091e164db498a825107f24b7c1b8828303de4e0ca1840198a5e010405f807f001e372c6e490ab02fa5ecca54928b036a0d2409096f7216d001e0028041002a0004003801902d6003c18280372bbe1f643ef881900c612e43b8934d27260154061899080c74d144c693a48033003c18290c10726431c4ce909c800f001400a8001000600640008003001e025c031814f07ae05b4b1c80072715018e0018001006e003c04b806302fa58e4003938b09721dc49c94007808201fcb9a96f713e2001a031c03726da3f5425c877080430944af54019808201fc0078dcb1b920e4c85597352dee001e12889fc800b0054000807f0006003c23a80070716065c2c98019125a18d401091d32072026c8d48287000a0ad48dc40218992047425f816100421c7c5b540198b26065c00780630992003c04b811d097e05845058b1b05a600840d281492699001e0018001002a01fc23a8019125a18d4007800723a640e404d91a9237209f415a8004800f000c0008015003214bc327800f023a07e425f8075038a26ec059800d000e1f843ec87dd0fbe1f3c3f2888d103220cc05185b12d86078c0f585490a2a06641ac814d0a1a5804a6d40a3a68a0e3c98a4075801e000400a84bf0992430485b85b1023a003c04b9735059e427426c8a8321aa2b3c21193c900da0e4200cc00f0032018e8e990391462475a00cc00f03f212fc01d8a13218e4e94b5981c50fc21f640068007269a1f3c3f2838f26310056000807f0006025c2948015071601d405180bf02fe4634020928b0912018c5fb826b0686044c079957d0426006440540a3801e121c244839302d6472c019800f097e284c9c94075802a0e2c294800308f2000403f84710c6a201c03885b72cf601d4007939680eb16dc53f967b08f211c41c597352dee1ba4c0c81f30cca10bc19e89870ea20892038c00f00e2431c8eb9319038a26ec143800d000e1f843ec87cf0fca558c9a64071801e120c17c9039235246e401b82872a390056294800100fe000c0078097002a118c03880bf02fe29948c680412516121c2448b9d04d60d0c08980f304264d8c1de97bc80e3003c243848907264e4c0078c2d23950056294800308f201fc04b84710c8a00540bf8a65231a201c120959b2c72601c26183e51a2e50ec1a39735051a2e7200ac0010006003c00a85b7300e59ec9bd4015800600040078097002a01c47ea8185014e4e4a038c52908f201fc2388635001e120c61691b923520ad413e803711dd0056000800f012e42ac1c98185014d000600a80010006190c23a807f091611c429485310a1e10e404b810f00ea02bc03881251fc101c60b785b10c8611d403f848b08e2) (ReplayFast.packedGroup 6 0x43c338811281f711d436186430b0e189cc27866c804711d402086c30c86008c59a86730ef20f5448a979d00da18ca011c04130b211d4245968d0c861b0cb6380970bba178c03586271c46008c00d846d004e2474a5483a500de048c1a4840f1812042c1b4894701f6049cb9e81570551049e361810f07aa044e0898423246d044e4c78a1b05ca26aa087c6c3126248da051c0030696000c000800500c6028c087819523da10bc38f80c316320674918410f88ea1b0cb9a86e90afa10bc38f81090bb5028e001834b0006190c361848b0002001c03180a30226023447c8bb108ea162c087411380060d2c00080050006001c03180a3008211d436186430186044c59a86730ef20f54918819d024e516c49c4127922a046c2d084750c860de426380fb016656fc9c341138006018c00380010146030c5d8848b08ea1b0c32188f9021f160c2c39231033a06da061c48b08ea1b0c32185810b1611c4210866c81472ec4321848b0d865b1c23a80972e6a5bdc26a86e900be14f42be86090b42160c2ed866d0816009c159976505960cdc20786f10ef20c6449a983f07be523c0a7924f013b0674ba7809c813725c4273896e811b11d43618643166a0f64339406380060494002c00308ea1b0c32180050b6e3b5428d403f88ea61aa002c007000611d43618643000a062c01f94bb0ab2044a01fc003000e025c00081c3000a062c01f848b08ea190c918819d021e10bc38f896d08e100fe23a86c32d1a1ba4217854f0aaa2ec438f85db141213fc50f40058006001c04b80010386001401f842f0e3e02340ce8063163102360009047011a05ac910408d812e00040e18469163101c62d0834a80c705540a990a0807f025c0e1968d085e1c7c9088fcf16310016321848b0d865b1c04b81cb000a0a8c01f819d08ea1df44af86c30c8619cc24596c7122217742f1809b2a0e11c42b294b3036d00fe321848b0d865b1c0e582a308ea1df43398097000a48dc48885dd0bc6026ca8384710aca008ca5989312952302421840078002018c0388007001e07647b4800f13123fc2003c007007e0634000806300e2003c03acfcd1fb63ef413d822e80e302bc01fc753000600040038191031e1df4031800f012e00fc24485b72b9259ec03891cb001e00ac4f6923480e312242db967b2e6a5bdc02a844309b21b5436b860f067a1e6c0e0971e807f018c000800f007e01c48bf953323ad01c60318001007e003c1c1400780c600040078007015e04a40a3807100ea05747b4407589920af403a8a9e80e3003c0318003000e000405781470252025c03881c305820b3c55481db1f99001e03180010006003c0038071011a16c491f90c113da474a046c00300c6000400380710436003c04b808d0146047415e8145268a17b490e40a3a3a6132c8bf408d801e414481c8989218101c62448475030d001e00080630006003c04b81c30582023400386c700e21df4217871f24222c62038c00708ea01c4230849a80e3001c36381272f0201c423a800f018600fc236854b03d2028c3a68502824f001c252856080e3001c23a846b0cc612942b14007801e0b0403880070292030c09384870aa6050c1c94149801e0b042a6803f028707a405185b5163d049e23a855f093a030e00782c108ea11c401f80a31271001e038800708ea19e433982770b9e030c25a8713284a5cd406f83928187003c1608475041e34843a6803f018607a2038c00f058218d49ad8071007e07240f4877d0187028c5908b270f462c92051c29b2909023610d84c9163612fc03a40638006190c23a848b00c601ec23886c32d8e000404b808d0a460de426480a303260a9c59a80af0c421c3409480c307ea0cb419b83390e66049c165866c81871b0c31080af166a190c23a848b00f611c4b638bb1024e1aa40a1804704ca23a2051c0030c8611d4245806300f611c4046852309920de43a286c32d8e000404b80af0252028c0618149088a1c141968783054e0c8a0a4c0af2b22190c03d847506f21d1424584710a461b0c04b81270cda31440bf82cb18c618ca061c0af02525644321807b08ea0de43a2848b08e21b0cb6386212bce0a9c2f194752af210bc38f832d15ae1ccc715812703fd028e05781292b22190c23a848b00f611c429184c90d862ec406181270d52050c59a82a70816028a0a1c70d0b8217c2093c57f024d030e057864308ea122c03d84710a461b0c31082a7085e028e38f81630285023603180030292025c0928643091601ec361824f014602bc03d86c30c861884af3808d0185052600181250006190c23a848b00c601ec23886c30292154404786208293000c03180af0252190c23a848b00f611c429386c3126e000404b89c90e3e050c05186430d8624dc38f8097091611d403d84710a4e272405795910e4e579c2e085f12af21c4c56b8fd702aa45ea0a1c129153a04747b241278b1a232a032c94b09e62562031c0970006018c0008191043613240a18149016211d436186432d1a01940358673038e1114382832d04ba18b42fe86270036004c037406b89161b0c32185e30c2e262c3994065891611d4a5d86430d865b1c4a384710e8a0de42c3857d0d5217f40b0817f166a18cc1ce806b00ca096c09387ff0ada26a438f417f8c86122c36196c728e219c4a3a840b07b5058624584750c86)) (q (ReplayFast.packedGroup 6 0x6c7cb800f0002006c01e804b815e419a01ec0010006003c00d92a325624a045a483a30fc2230493886392a824ad2015c6c50916180c22086a91a12559200dc001003602bc01586430d86025c7c98f8d005b122c20e402b803602bc0008f87005612e400d80af000200b47ca8f85007a3e22016c02b0972006c057847700f6122c0008097005a3e3402f8c051ab23e4c7c4860310e252ec36292e90096217c7c882611f322d1c35585e7059618a41ff87090e0a3392016c0011f2900ae00d80af000600047c7401b812e02c4015801b0916000c000802d0972018cb3d85a1159626fc21c805080c700b423a86c30c86122c04b927d16920e8c06f92950fbe173c37488330ce616843ab8acb0a9215044df814f075a143c0eb86b2805b4a7cb469290803700048318f1f0002006a015c0970162000c000802b005a5a34933800100065a34948929724ee30ec31c83a30fc22304aa0929a805b4a7c955927d24da2d241d186390fc22304aa092ae80570004831801bad1a4172001c00f0002006c00180af1f2d006e001801b08f600042db94bb17c5006e001847b00f6000400d86430d8602bc2458d591aba3e4c23892d329fa17f4393401b8002000c00d8189015e3e341738f928037000400180af1f223e347c981291eaa3e547c48f990906180c43882c30d8a12fc35e804b1a2634447c380fd056a10dc9fa85e906c2331407692ba8007003c00080031f2e006c00780010006025c956929920ce4a041d187dd0fea1f8443382070d6a2d242db84892cf64ac495a803708e639cc73a97352dee13542ff861b0c3a00ac4df802d00820e14a8f842f251a057c20d85cd073e5dc40738850805b26fc01b8b5d232659cc0ac80b714e2498a015c4731ce639d42008635040228e40c287612519006e00780010006419c95492811692120c239803707461f643f2929924e20ad4ac488ef137e18d4200400380061d4a00cc2d509a1001603f852908e1000e002848b00360064b3d837d2d1a16840018001137e49dc01592928033006c0028019005a1b0c103402d800226fc1a592a524fa1684015c1330a3a0e8c01687d88037001400d837d2d1a000c00089bf24ee499c1d187d90fca0ad4ac492928037001400d80190056122c2398523012e0c9c2db800124fa018c26284c3040e39ac94a926d2dee526c15a8699114d018e00083a30fc21f3c3ec8b49035a0cac0a7806324da4a24272941a80c726fc8fa926f056a5d32015c019000a00044df803725564a9493e9295255e319c24181330a3a5cd42d48cb30fb1006e0028019003611cc29185b70002025c103927d252a49b4b7b81f706fe0ad434c85071396545200dc00124fa00044df8b4928621f649eb918f11ae4a9200cc00120c50016000809700fe14a4245847308e2190c003800506fa5a340018019252e499c50092928033000493b400781420322002c529091601fc2398471000200142db837f252900160008097252a14a4245807f08e611c405396f706fe06142ac85550d261a7c217918f255e12fc6724003a0ba000600280070002000c007801900c61d4c00cc0af003200140008003001e122400d86c72cf6081c2d081cf005601acaef87df1032003c0ce84cb03ce4d1421193ae80d700dc007923f243a483453a8e288057003c0e79051213a430486a819d04ae086200dc001000a006c00781cf0056577c3ef8833249a588c9d4401b8032001404b8003000212242918327000e16dc007801b0b2e4e5c01f85b708ea010402a96f70dd21b84258842f0e3e212c508401b800a003c9cb8003000e00fc04b800118a6001416784890a460c9c2db84750082003c02a97352dee1ba4a0586e109621c7c268802713b2270a00cc0030002001c002806b00060004002801b0ea60234002800100ea006c0018007008200642438a4d00aa5cd43f485b90d8e11d46e395eb08de1edc5fe40198036000c00080050032023660180748033000c00d8001000e001404b81c3016217943638041093a003c1608097059e01d452695eb0c32006409040758726003c34693928037006c003800300020014035401b812e02c40038041001e0014000809703860b049cb84872e6a5bdcb7e82cf0036045a035c0af001e018e53480748037009c5608966803325e4013896705be258a002c0030696006400185b7000a122c23a86c30c86001c04b8063003601ec0228a6908e21d141bc858715f619b4628806b0c86122c36196c728ea2432031c019000616dc2d08005091611d43618643000e000404b801b00f629a43a28587085e19b462886a90c06018c035cb352bce0b2caa9945f2646023c07b406397621b0c33682b30e3e51c40ff8fed2ea23e0a011c08d03290066001834b0006006c00380050b72122c23a864300f611c402286c32d8e06242ab85250a4e152cac88951250a1c9caf394750b8200642f894ab0e2a288200dc753000b02bc0318005000e0104001864309161b0cb6384750002028ca5d80c3003647b40ca842f0e3e6164084874506f211c4a3a857d0ce62db4aa984e716d5006e23a848b2d1a52ec2b480410c861b0cb6380970046053c04685cf0bba178c0358e2301f6006c48e8227074a01bc09180e7013a1e5c2c18349013606746d682ab1c79027601385a109161b0c32180970cda102c159809d0d86) (q (ReplayFast.packedGroup 6 0x45221bbc0011bd90dae0008f4686cb00047a143618002445a1afc0011e790d7600090da86b3000479d4357800244521a9c00122090d2600090208653000480e432780023c62192c00120450c8e0009012863f00046d54319800243ea187c00122a90c1600091588607000480843018002439a17cc00121d50bc6000901e85df000480d42e58002457a16dc00122750b66000916c85af000488942d58002455a165c00122850b060009106857b000488542b98002448a15ac00122510aa6000910285430004892429b80024372149c00122950a460009134850f000488642718002456a135c0011e9109a6000915c84cb00048b042618002453212bc0012211094600091688493000479b4247800244b2121c0011e7d08c60009164845f00047a5422d8002459a10dc001221d0866000900e84270004880420f80024482106c0012231082e000916a840b000489541fd80023d420fcc001223507de0008e0883d3000470141e18002382a0efc0011b5107760008e0683b7000470241d9800238020ebc2930b5625720d3c1fd034e1ddcbfb95792e89074e00681c4839f1aec5c441cd89021aec12341af89762c0a047c29502de023c4338865113622fc8c440f3abf21e2200ec01d002203ca075c50b14f5007e00f95eb01d503fe4ff81cb293204540d7975d039a289407f84ab0b3107362828507161906be5ef850b156503fe0e589ff2eba160c0e487170e1e1c4c36b86f30ad252641a1833f066603fc1fd81cf26fe074c2858cc71a5234bc39d81af0f2619fc3098d2d0d0a1a0c65641af80020d44480890528a62044ac581af18e607345c08b9083a72c3c3d08b0c839f0fec0e78add161e2c343c883530735073e00083fb0a16331c6948d2f06a21e44480890528a62044ac581af18e607340e98b91170233ea0e5cd1309fe140458641c99a62142c58841bb8002081c23985350dd206b40da81bb22a619fc211878d0b5a27920ddc00108e6081c374914a82930a5c0a441b5834606b435a8473036a1ba435d81b78002454a0dac0010d6a081c35c86bb22ce45ac8b08481036a02bc00441b58002081c8b091150b4211cc0da814f0aaa1564aef81270fbe43fc40c8821030a43b43968fdc836b00047058e07222a11cc0da8c110efa3f74217871f11c205ac59e867116e106d60008e0b1c0e44541038473096a154c0da90ed07ca19cc3728678836b00048b085a1023a54d48a990ff090e5cd4b77955e835b068c05681ad0002441489b8001004e1ad410391350902379404584730cfe06d40db80af094e404c041874d0d6e1e3489c81bb18221df462e842f0e3e05ac5bc41bb800216840a795df024e1f7c87982411032061486f8c5d0e3e386a0dbc487034906d600081b70002009c35a8207226a379404584730cfe02bc25390130aaa152c2a980830e9a11c435b878d22720f9486f8165023a27345518737173106b600084730cfe06d429185b7091202bc8099105004e11c431a8083226e59ec89c8037035a0a7c62e96530eae012c89141ad80024414057901321e612242db91372cf644e401384730a46020c2388635006e551c14f87dd18ba1fd40008de508e6040c86f81ad0316130c29c836506f506d60da8082836f121c89841b5800244d43c6848108e619fc2d481a5015e121cb7b9735202617dc2698267220a06d4200955b0c6a437c34395e3118d06d60009105004e44d40e190f302a6067c03b8b2717b618d42a78470834b000489841a3800206740d180ad2265068e7e2819d833a02b40d1800122b2449c00080af203227bc211910a834702b400086bb22b106760ce86bb1fe5068608e8a86833b00047a3819d03423ed415b82f110761f6c05594311e5506867c784231fe50676000819d015a02bc4129018833b06840ce8f2a834300040558f46833b09f47da415586e605520c3c18708e1064e0c181c3127906461948408830f0e5c0c38594831f09e459b41898dce14b40c383a70b29061e296874b08e105fe375864d06f1058e7c3863d2a4d05860dd95ca82bf1aec6f7415d899230820aac82d04e1052604393d326bd051ea5696af0e850516231846b0d65000e2399735090e1354001864d0daa14fc4b440c5818a5cd20a1c4730ab904ce0009162824f16acaef95350fb2221c27a8e0c822f145c7144113aff6288cb75410f8332497a085c74912020acc35c82f107de5432084c16902061fecb1140ed856e03b207dc2b3108d03de42a80f1856e1ae4460883d0f9e4f9417788a90b9e207a076c7f3105e583406940d789722582064c63911fe5fc2061c63911fe59aa003c07f0916001c23985290c8611c205ed0011f924b9c7f640a7ad660e8a051c16d09d1024e0be96388123035c05e8093012102865a18e9080e301c4565409d8e3e2dc2035c29700d5026e2d9838c812f10bc3c28b76811f10643b383ae811b173c53940758c0a03c201ec473045900863628021040e00f2035c6bd0409018e38784ac80a34e041c38470809718e41458a38807b124436c95488043017c30186c526c2006e9f48628801f21c47fe400388e6123a000c00f0002006c7cb8001001e006c02580010006003c00d92a3097200f401b928116924a6495680552dee300c2d084cb137e008450c9270804339cc73a92a32d862f4c8c983d70042265a01ec001001e) (ReplayFast.packedGroup 6 0x7768df8304839b12d4023800903ba07842e785e1258e05940b683b709860c120d3c047001211d43b9819d041e0a8c123867b04fa1b7a0cec047001211d414780df0b9e19cc363822c8073067401c83c6833b011c1e44107820e3c74055838e820f3dcc7be838f020e3de47bb88f51f023e0c1158f70820f0e3c6aa8d511f06108c0838f7f04223e0435d819c820f3e0c08395df0fbe20643f0883d052e0e3c24683f700b63dda0cec9ef1ee105465b18f1d02a23c6a0c7c7c3031d06467fa8a0d1fd9063e7d782831f39063608e842303c9060e23a837915c9058e23a89d3008e02c20b0c16101b2063c1ac4161894a06347cb8f9901a63e443c6816101b306347cb80d303063e52069c18d1f2e0d64246807d1aae356c0558f891e3e2d240b18f8f08e60fec29185b70c6a00dca1887e10fba23043fa81911f2a1ae451c930327ca1d5c37d85d12b9214e425a814f1f32061cb27875909a63e2c0c2818b137e3d5405b80d901a60d4418588410fae147c2544191831a3e5c1ac80ab1e3e058c7c785b7031f1234b3d8f92831b0d647c988f51f19058e1ac8f89014e1f7c41987e1119a1f8c7cc86bb02c606042d784b909963e342a189bf00b65b9422584510e9217dca88416380e63e44240816283070d647c480ab1e3e1ae47c88481295a1f844668f990f1a1f1c7c34181829e028c54788fc82c30d640558f1f1f2e058424696791f12060c0c08f9083073e3423a8359091a01f4b72805b29a617dc2be858508e202a431a8f87056621b4463868883030d647c480ab1e3e3e5c0b084811f1a5b942fb88ad1f0d058635d8f8882bb5cbc9ff960682ab09f410241138b46123424484870525043624b864680f7068c7f84047808e122c23e807b0c8611c408680af00560dfa086c0af045d011e02380af078d023603d807d0011011e089808d015e11dc03d804714d21b0469f819d071e0d9433f82cf04860adc13d846706e611fc0288c1c808f02bc1ac808d015e05841b28113008e09240ce84c10cfe0b3c12182b704f60572023c10d02260234057816106ca106412481670d8e06040238ced1c5a090c3ab838f0c7a0adc13d81548303044c04680af02c20d9420c824902ce0d7c1f78309034e060c1c78723048505860578249022611dc1ac8161033a06343be8d3d0a720d7c12181fd039a09aa0b0c113011a02bc23b867f02d204241c7824330d2060415b835f059e063a086c53501020642046c0af0776090c04682a703de0d944e881fc811b0a941af4039807202bc1dd81f903be1ae40b0810d08ee02bc31b836506be05bc3b38419052a5bac0238a27117222fc461824304d6500c432883f056e122435283b305da17ac0f68307048a0924046822283f3077c08680af06ca0e3cb7588b90412090a0efc161021a11dc05781df03f22fa41c78109049107e6057835e83bf11dc057986906bd0586057835882b70a4451f81f8822702bc1dd410d807202bc040840903460d7c1dd8d3d0d720d9414a8419021a04a4000824902ce00ec25f96d903060e3c0ad87f91182593c0fe410d9a7a0d9414e838f1be6090a076c5ab0b6a099201cc0af07763764121402d807623ca004c383064e5cd419380ed069200b4178803906461ae410e8043090e00241dc81df063e12e4194887502360434252832507ae16cc04d8113029e05a40ab838507be0e64744831502c2287210ec48700120ee401c81df149a12e419485ff04b60f5c2d8821d064603b41a48303059e0adc232421da82a45141b4863281db03b4194402d843a0d2432186c3005a0ca210bc6430d86188410b8672843b0ca4191867f00120ee401c86c70bca0c0c16784b9056e0c9c12d88630e520f5c2d883832e6a21d406284d3228a046c26b8bf908ca14341c282e9112205bcb8a400980120ca210cd7812eb25722016c02d070503b6076832680130c9c29a8009069203b6b46838280730e0c01c83268017002ca524039843208741948487149a180c1a4800907be12ec1a48039064628fc178847507ae04740848169073201fc1fe82ef125a0c9431a95c10606205413c80ec87fb0f7c1a48623060508761948219080e121c526860306460d241fe82ef0a2208721fec4870646086452686030692101c25c83d70b62249c1cc8e3506060ff444d440780120d24b468328843b120410e8302880b1d7c2d986bd0f622e1c1e88d2488070d4caac829087ff0a5c14582b887fb1f3c98040f382ca0474aef81c50fbe02cc40c80f287f701f438d4239806a28f20f2d603033e16b40f241d58076145caef88df2d7a1f740ea823887f316148f143d3852e021c3f087cf2c2607b44608e5d2de6173c1e943f78b6a1af44924001800211521fac001178508f6000823c87df000448d43eb80021f021f4c001227d0f9600096cc825f000409743e3800237f21efc00120110f5e000900c879f000487f43c980023d321e3c0011e9d0f1600090f6836300040d843c18002453a1dfc00122710ef60009110877700047a043b9800240621dbc00121d90ed600090e8875f000487243ad8002435a1d3c00121b10e9600090de873b00048a8439b800243c21ccc00120150e5e00090fc87270004879438f80023ce21c6c00121e90e2600090f8870f000489b4385800240521c1c001202d0e0600090e086ff00047a2437b8002)))) (q (q (ReplayFast.packedGroup 6 0x255c08389eb1fe901660008f2e8057000405840178002005c01588f5016100ae00b8061180616e400b80010162534c601802108ea1b1c045805900c20584b7286070bfe019c29e86d91a2e0664972805b0b42121c04d802b2bbe1f7c40c949524be389c7ee80910efa062c1d540678fd24b9403e8487290e3b7474084dd0db212bcb948471020e18d4aa387d900560bd44f5900680c3005c60180010b6e02c403d805b2dca0fe4303948717960b347408017000202c4a6984d50d8e022c23a807d021a0cdca3a8487180615f42389581065e18d402d83f9290e0acc2c1805903025b942db85a10042019c631863309720182033c0d30002132c8df81070eae12f457340619806168436380010c3e1c14c2d813d19ca22947df8b39097a3eb202cc01718061b1c01080010012016cb7288f502c2181c799805907f23cd4a4384230d762f2c166832f26462bc4280850b19c2616c67d40598002005c00488f52dca181ca6986c700023cb4799816100423cd413384230d761e340af85bd1e45006e03e848d08e1005e6bd86c700c2022c03385b700020114058807d08ea04340b080170b9e51d42958537055601ea00bc0170d8e0274631801b0eae01641a18331088a08d202cc06100ce01142db8001016201f40b0849d0b421b1c23a825f06da18a405584710a1e1e647ef401b802e027463186c700c2022c03385b700020114058807d08ea04340b085a10306190c03d823300b202ac00d405980b202a204ec6c700c2019c2db8001008a02c40b085a10c5a027402c8605047e01ec054c7490996041a04ec00108ea1b1c0228061016201f4033810d0b6e005c319809d0c5a022c0b085a10042032c5b180ab030619dc1ec80a88157190c4ed40a98e0a1114bad832f029602a459a82cc815311d433383792bd60b3433586f0813b5f344bd401780c2019c2db8001008a02c403e8161093a168436385e5015603f404e862d002e1cac13b82a328625e9438f842f0fbe20640f581e702360664054823f019606545b8875d0991032e23a80e8813b02ac03085e508ea1b1c04580670b6e000402280b100fa04340b0849d04b2094c399844530b606f404e86d9030612f419f942f08d610bcbd2871f0b3e2dc457a88a48157179436380610116019c2db8001008a02c403e84750c6618a411b80cb01560654074c92d0872276a065c5e5097a1a3c15187790c261bacabf40ab846e0584bd2871f085e2dc48dd9287042e184a04ec2590bca00040588161043e10c41798edd08721a3c10b8b6300464a1c04e408b868e0cd41a083450dc61c84bd882350bca097a033c001008a0184058849d0d8e11d403381610042026c0458d891b1a0844015c02b1ff1026e010814f02ca2d8cc128957000a024400a8241028a0cd41a297b10aa612f412f40919ed63da40e78f58811700840b095df0fbe20646bf8d7b1fd227ac5438107023a00547af4067808a05847f08fdf0a2239c2030c6c702c501764ff975d039501160008f28807f00040a78157151e3c72015cfb7039e3fea010c0011e4a05840108f7316c6551c3ef8833008a01747ad83bb02c2000479280211ee6551c3ec8475091a01f401584710c6a14dc7e682f51f8e3ebc01f85b718ba01441b980830e3e10bc0f0405d82c20004792802113da3dca015c16100023c940108f732a8e1f7c4198b6300563f1c2918045ac463f12015c46b02c2000479280211ee62d8c09384811f863f240158fcc804305840008f25008a3f140b696b30fbe20cc010850f29a100861dd816100023c940228fc52d661f7c40c87e110ce3ebc29b8fcd13d23f1c0108f5b017e5ba462e83f10196020a010c3bb1f5e05840008f25008a3f1429b8fcd13d23f1c0dc8475091a01f423886352d661f7c40c87dd0fea1f843e7816d006e35ac6b78020808b000479283bb02c2123423a808b1ae200547ad816513761f7c40c805d1f8e043c1dd8957008a0eec7e196e501d2521a022c475077612340458d71002a3d6c294816100020114792405d88ea0eec246808b1ae200547ad852902c2000479281b90b6e5c7cc038af5008b053405981c4804304c408e84bb0b6206a406a81e303d602cc00680b5069a0fb40a681b106e2203c13a82bf109d000605583bb0156011c1e4816100420dac022838f02ae017412480010976026c0fe405d81560584010836b008a0e3c0ab85b108ee011c1e484b92c46225c43b962506be2fa41b2813b04850116055847700420dac02383c9008a61a4121806106bd0116055802106d6011c1e4816100720d9414a816f08321d9c0338249008a05ec04880bf04d65184a358624804302ac23d8047079200e40b081fd084607bc25285b704d608bc1bf824f004221c4161849125d211ac69e824300ba12dc4bb981b085e09fc418819283df00e423d94bb045d07862da8cc8831309f415b886d084d05fe23984890a46061c0c4817f03c10796291848914fe0cac255820083c350bc146833f0f35077e4bb8aa083bb1c143bf41cd83fa09ac3c683c6834f3fec0568264833b12d40238009006e020c0ce86350c860b64123827d062e0adc06f87e10fba2ce42e787cf0fea083c45482a3001a07b45ee80b1076e010c0b28e36833b011c00484b5034e083c0ce87570efa07720d3c4b5008e00240d384750546073433d97bd0eae) (q (ReplayFast.packedGroup 6 0x23e28884810c6e01cc01b9527294a114c3f188730112196421e4057807e3f1c00d8fcd0902005c7e580011e4a00dc0b0805716c6041c28e8adf1f5d015e02b847307761234002801b002e3f0c02cc08f29a5015e1dd803f231a06ccaaf8b4c803700ac0b0805900ce12d401f801b032223d47f08a0d1fbd006e015801b012e00ac0b0848b00b2019c01f801728623f8c80087e10926534c41e92e509561374199833f022a015c159863b1ff9006e0b0847300b252ec2a58555007e0b0c7f48fe10056025c4f581070282006c32585ad00fa122c0798d7f186e3d7a04bcfc911ea3f0a048c161007e005c7fb8a0d1fdd019e00b8067118a3eea033c017051609f47e54063807e005c7e58ff713d6401202cc0011e5e000400488f51e5100fe0008063007e3cac23985b700b252ec797405981a60004031803f1e563c9402c8f330d723c8c13f82b700ce57243ab918b118620fc31d8f3480cf00040318f251e663c8c15b805904fe019c35c800901a600fc795847307f618d46a08d43012257740248f1d1be63c9c0c582eb062a14e42e185cb04461d5c12285c50cbd02460008063007e3cac23985230b6e02342448187002e00040318009007e3cac23983fb011f509436a97c880cf00040318f2500b23c847998dd91e4500fe06985b100c600fc29a80011e4a016400b8f3508461af43af808f012e065c0338194811f016400080631e6a1d7c79280d3084616c429a808d0912005c04780910946129404e83cd07a22fd404c409d99ea14fc06881dd0e1e0e7a048c08f00b200040318f350ebe3c9435e80d3084600fc29a808d0912005c20284a1012233f429f96d103ba338427f8cfa812328b49e383d1161e142c2808d2f11ca3452047c0590002018c79a875f1e4a1af406984230b6200fc0468489002e023c2028b9316e6128429f8a2d278e5d6cb6881ca811f12945b78b8b145a4f1cbad89c080cf00040318f250012016406996e930063c9c1b8808e80c7016446c800101620164069806708e600dc03180831f8a05b404487df106602a2031c0d300ce11cc0318059012223d404e92e708e63f7a04ec8f51fd102460698059295a1f7c41987e10f9e230403d816d25ce401c35c81492dd6588c04d8fbe80cf018c06980910d8a1ad402c80bd00ce3f3431b809d00f605b43af803714090276a1880d30b6e016431b87e10fba23043fa865f303a1d5c62e95c9093e062cb2984b51eb627dc083406780c6034c36280310d6a01f402c848925ce01ec2db852307f6061c0338635013a1f843ef88c1107a206432f87572b92127ca4c814f00b60fda05ec09100b2034c04180bd0196230c3f196b714ba041caee8f6a8197034c2448091006201f429185b700ce018c36281871b4e368c80380830d6a01642b4935f0eae572424f9499029e5b942fb8fbf0117021c3f087cf119a20f48f8809b115207c404540bd81a6018c3629007037e032c03d409181a6122425382070b42024403d972f0fc2230405e90070197016404180d302da05243ad87652e5e1f8446093e51b4e368c466883d0ad2132c73885d11fd2041c22585131156016c08540bd80b2034cbb592e71f99024603188f501a601647f494310fbe20cc048816d015312e4b054091840e3f7a031c06300b202f40694063800202c404885b708e612240548063094d02a6048847307f6192403e82190a4616dc2448017040e00c427680670b2a0a340f2949903be062c09485b72b920f641f340919f9202447ff40a78b6e594a04ed4ad00b1024604880d300b208bc04e88c30fc65adc52e8f7d2dd23d9204ecd931b1e016435c863701a615a432e809d16c6041c04387e1119a1f3c7dc89ef0312559c4548423083e07c4126808b104622bcb6b409d80b21ae431b865f045e02441c580d302625ba47b28a5d02ca1f843e78fb9013727bc0c495672d1e22a420f84132eae07c4b37824c8123034c02c8fd7083205ac04387e1107a3ffc7838fb8811727bc209841f056e18f413e8d450d12112c22787e10fb21f3c9eb974d11524b240068903026e066c4274059802e01647fe406380fa5874b7294d32d2e1a4ca43858f0bf1016606980590d6a005c7e580011e621b1480290030846018a033c333067e0d0c219859a80b3005c06982071fde01648018fcb00023cc41e485b1014e39c426587e11fca112c2288f7f119a016cb7287490bee0acc190868a80c727bc7dd405980b2005c1e4806191ea3f9202cc0171ff9008e2d189848043108c0af40178042005c7dc402182c2008400b80610002019c0108023002e01644f78023002e3ffa02cc059200101862119000807f000400480d302d200fc78d40598d763ffa027c16d009e1512011c0010162005c36184750c86008c339806100c614da011c0170002018421c86c30c8611d402c802b0a6e0fec0118063869601f42c3857d29a6243202cc0010162022c3be8757002e0184069843900b22d8c24586c30c865b1c29b84990a1e0244338809b08620cb41b388e900c6063c444409b8872034c5b1848b0d86190cb63802107b623a4131818f1365024659a82a31fda11340df89d48117005c000806101a610e402c8b63020e122c32186c308ea1c7c21789430c8e02c424c94e50f562d7a033c0171e5d016600b805880c3005c800802b0042005c0b08059024a) (ReplayFast.packedGroup 6 0x39c40084045808a018c0258f5b00a21af47b54051802200dc031804500963d6431c8d49007e3d8c6a68f5b0a6a019c00080770baa17440b0943114721f649eb80511ea605444f58bd5129209b405d8b2c80a3018c0088067006e01140258f590c72058451c875708e6006c9478f5d053e3daa025c06300963ebc00d80511f7e1af40088161007e3edc2398067091a27aca188f710fc2001474388c10c6a373c7cd404b80a201e40b0818b00c6012c008848d007e023c17380370132016c04e810702c200fc02b8fe0813b11cc00d800525c620848c68e870c92487c6b285bb28910266047804b00a2062c01f835a811f3f24008816100c6006c028803f006e016c7fa9001089a27ac7438f7c80f3006c17f833b065a04b4b694051802e0364246807d08e6006cbcd80510022019c5b18107010e1f643ef93d7103201e40008017055e0044033803f0e3e10bc61a808d06e63edcb498fbe811b3f74b528fd480f300fc7e38faf26ee3172031c0170022019c0b094310fc21f3c03c80631efd01e600b80451ece3eec239801100ce123400d8135000a2994743863506e25c647d4404b808a11cc0088067091a006c01f801700963f2c7fb8fbb20063d9c15b863d28622ce43ec8fa905ea01240468f7e809700440258fcd1f7a00dc18b804b0036123423980451ed23f347de8011006e016c7d58049011a3e0401f8ff90fbe20640b096a5200d016e37b80108097016c02580790d7201da03cc07900220114033848d003600fc7e38f5b09020854064865d0a3a22e47b99403026a299474383712fd23e72025c011006e016c03c804508e6123400d803f0bae012c7e38f5b1f3a01240468f7305ea603a025c5d50bae004401b805b00f214d403386b902c206244f7943100960d5420c84230fc21f3c454968f03e25dbc414824c80f300440228473091a006c01f80171f6e3ebc7ac86b900ee175c7cd8049011a3dc417a87d92d6e036203bc01100ce21f202dc6372f450116008803300ce00fc022816102ca02243f087cf00b63f1c7fc8fb703a622a202dc0110066019c0b0816501121f7c40c80c7025211cc00d80770a5216ac08e925f03d6066402d871e80ef004403394eb020d016e6b3928f030a0f0c54a4045812e0044033803f02c20594bda80450fbe3fec40c81a0808b004403381652f6a53ac3ef8107103216ac08e8a8703ae03cc0c28fdc8023000479a800100223c6c00b8f311e4618e4792827f007e3cb40228f2b0ebe550445f883328fe05a406c4045808a00040088f1b002e3cc47928f2304fe006c239805b029e05840a88423251e04a40e88077157a2afc1e580cf157501de11083d515ad016e022800100223c6c792803f1e5a0584211805b031a3c7202dc16108e6000400b8f311e4a3c8c13f801b251e061409481d1152a088454e40458002004478d80171e623c94791827f007e3cb41578f271e6a1d8420d804502c210bc2d68167050a312c2ac8c44808b000479380171e623cd43b08f250d7a09fc01f8f2d1e5614440ba85a5283a030a008c03f00023cb400d848d1e46004403b8f2b08e6023478e851d008a016c7928f35081a01e4799408da0ee201a03bc0011e5201dc000805b00f321c47974077807e00047968511002e3cc47918f251e66115c2fb96e51e51004600080171e623c9400880491e4237647998f2f10e23ca202cc03f0fc21f6446094a51f8e5bac7ea4023807e000403d8ff91fb63ccc2888177006e008a02bcfc313d63fa200dc05700b2058400b80771fca006c7f38637007e3f8424082970d7235f46bc8073096a52b454c87e10fb217542e8883d119a05e4429851911063fa445a878d0c761a1c15d943880ef005c06c8487003600fc03b826b00b6534c255808c80ef01dc00d83c700b6016402b801720060a5c6cf8da1090e01e423996e529a612aca5687e10fbe3ffc41e88190bfe401c2d686bd13d618ec49281070566053c00294871a2e0802046c4dd022a2e1203bc48100ae0164243801b007e005c03b83c90c6e1ae4a5687e1119a0734af296b480ef01642408057007e023431b86b9295a1f843ec88cd05ea5b94a6981070bee4b9425584dd00ee1a2a046c0590902015c04682b70c7a21b446396e52a9e015c00b8320811b005c7dd405980023ca402c888b0002006c799803f1e5a120400b8f310c6e3504004805705ea3c74b7294d30bee12ac26e874300ef0ccc1a180fa80b3005c06c80011e52000425a80171e62015c00d8f33147e3c8401f8f2d0b56120431b800900f2016426194d3009200fc0008f2d1a82350c004808d09a61fa426e80772a4a0ccc74a40598002005c3f8807908e60024246801b096a26dc78d81d12b463c7402c800480f3006c03d8057096a00fc00b800100f2400c7fc8f33052e283406c4079803601ec00b800100f23cc404c803f002e01e47fb801b00f600047988037096a1dc203cc4c900f212d400d807b002e023c06c803f00023cb4aac82c51125023e03c80570d7212d451f801b00f600fc01b8297011e587c0448fa51faa1f84024831501e23eda03cc01b00f600fc00b8001099201e404c8f2c80f3120400d807b0a2218dc25a8057147e00040b0816d02de3c847938049062a3c8c03c827f01ed015e00d84b5007e005c0008fc71e4a3f2c7e6805700f6023c04cc16d01b1))) (q (ReplayFast.packedGroup 6 0x4c25f83008027006c198830d11a200d429a8013004e006c01c805f005e12940e581b5046100be2439735046e014c0378043015e0024239834506861ba401f84dd0a4a050c017855e807f121cae48523065600be0f9814f005d00e601a847311a2004c013801b068600e446584e1285e081c37583790d26183201cc01b00a608dc057800911a201bc021803508e614d4009823f067a16dc252849d01fe04140da839d129a0f9446980de806b006c0578009061e0c04b4f87df103205cc10d8387023a57041164013846e23440099530804f00d401388d0806b08dc05780090662006ca3c833d06720d141a196c50026010c02084c908e600d4a4c8b010b6e12942a9849d086204140ff81b6806b11cc25a833d06620d0cb9a805f284a557c36a870f0e2e081c18e848f029e00bc33284310f365c7c0e0813f2d4e0894165402f87ca4b1a013c027046e014c0578009003608ec19e8343132e01040e0806f0bea039c070845d005e00d4b9a805f28225c7c1688538806b5264032821b02a648c2017c343057a008c1e2860b02a652640324027846e014c0578009003608fc11d85350992265c02080a300de17d407380e100ca24fc40e805f15820e1a010c02105c9006e00d860704ad00860ad82688037014c11b801b047608fc03a80af0012009c011802108e60d0c30394990c0208ec19e833106720d1430d84a50862036c580871f11a2039c07084c308da305a013c3430c0e526411b823f0476014c29a816d09920104013806f0c36039c03280e0804f010403780e701c224ec013895505be24fa00dc02f015e0024303801a805f08dc02980af0c0e180411d823f00ea0ce41a28023005e234403480210d8e186c252824b006a11b401382e31a1e0abc1ec8142806b037443f832b092a158406080db28921c7a010c23b047e08dc03a8023040e181c19e833108621e7c1ce8021035900be11d823f046e01d40118607067a0cc419c834506865b14009802f09c200d41ce81b5035a072c218867d00430a4c01081b6806b186c25288ca805f0d1424495c90a4616dc10381f302fd008e0d182d4803712e40b685b1046e08ec029822906ee46fcaef84cb05561f743ef838d0fea20644cb88d10702071408e80d5016a2adc0f181eb04060d3a00bc5a1022659ea008c0390161003e54382d880171af40b84001805600fc00b801100e6019c02b816102da021c3ec80011f8e3f2ca5280628003003c02b801102c210540008057002205840b6800f00b201e40114001801e015c008804b001605840b68067010e1f643f080730036005c0008e8702fa0ab401785a702ba2d042528b450ca2195c02294a51f7a3eac01a8050808b004402b804b001605840b68067010e006c743802f02ba003c0008017055a05f42d38b41094a2d1432b87e1008a00d473b8fb311ea3ee2022c44d11ea3e82017c057002205840b68067010e1f8401f8fb700ee3e92007c0570022012c005816102da006c00b8fbb001e3a1c7d49567200601847fe400f80ae012c0058161007e005c7fb85a71f7600440b68067010e1f7c40c87e10f9e02fc03e8395083252540cc805b014a013c01781ed001e22a4801400f802e016c052800f0089013e0258017072a015c008803f1fee012406b8fa8808b000400b839500b60294025800b02c2015c008816d00ce021c3ef8819007e3fdc2d381eb02361f8443380bf008a006c07a80f9060e0ea41b888a50a62013c9fe8118809f0b1c164804f02c2015c008816d00ce021c3ef8819007e005c7fb85a703d600041578d992ba6552c27183630531016e00b94871fc9013e2498d7e8017015c01f83b1002223c4033801700b63edc7d78fbb1ee2013c06c92e70b4e067cb5b8a0d14b656e40d587d911424f5c005826d0d6213ac2bb404f802e016c7dd803f1f6e015c1d8801100ce1d9c0b085a7009d016e008805711e2019c01f801700b601ec7e58ff71efe0e541b98869200901ee02d801100ae23c402c802300ce005c01b80890fc21f643e793d700f2028408380d880f33f4447a8fd680b3004402b806700e600dc02c808880470114011405b8022015c4788161020e016c01f8fc700ae004476f880880ef00fc7e380171fee004401a831280b70584083838b00ae00fc1d8801111e2012c033807d002e00042d3819f00b60ab403b8809141a013c3f087d90fbe56e43ab86fd0f9e4f5c40c80b3001a0bf405d81392d4a079c1b8837508220f741f0831101de283c03c961304de366c3b5863f2f0901e620882b305c20b743a384a517d901de00b805700223f2c7ce863904721f64a8c848100c7025c7e6405b82c2041c008805711e2012c00d801700920c5402d8fcb00c61f6401b8a3c80c7015c0b085a7020e00440258045003600049eb959701661bb408d953480b7169c40487d90fbe4f5c40c82f680af011403d80571fd9014646093e526ea3eaa025c0450022019c00b804b1fde3d9c26080908097012c022807b00a2015e47a8fde8097012c0088067007e05cca9187df1066015cb568fb680af012c00884c100ce548c3ee87f51d561f7c41987e1118205cc028803f02c2379cb058fe1007e3f1c6c5801100ce23d4b728ff90bee1ae4045935e80a3012c008804500ce00fc0b097b50fbe20cc7f68de71fe9012e00b80d9007e3d8c0228f610a22) (q (ReplayFast.packedGroup 6 0xdc2398133046252b431b86b90fc228e4460875727ca0984ae48539122e173c1f280552dee130c0c59753111d0066025803706fa04cc15a94ad0fc20c4c226826106fa16dc23996f70dd200f434b8025003208b2007c001002e003c18740178096005c01380290502084a014c017004e0ffc29a83530972000412b805500520fa416095df0a8e086c35c887105ad00a600082572e6a015400180490a6a0c5401480a32bbe1f8410d8871055203c416b402980060c54024817d136214bc50e4027877a005e01b816d00a2022400b87df106605b40998535000616c425c94d105565fec00d80010a1e0f944d882ca802f00dc0b68535000602243ef8833002e0fac1df82b92c4653442018029000206941c9850f0512249a00bc001002e000c02085b1237e1c1c10283c1072a01544c8968d056e094200bc16d006e02243ef88330fc21f3c1c5801700020aac8df962306320e6c01683970cae026a00bc0010006024c0be801702da00dc04487e10f9e14d400184b91c522ebc287980113620dc41fa968f06c1005e001804102da14d41f18e290782143c243973502224a2c744400d85b227ac1cb400380020034001830f001a000c007c05700450036006800f043500360008027001e0c0408e8001002e014c2b4803300720e242978033023a00e41c485b109765a7c3fb96c30fc21f743ef84510f9e1fd440c8833035207ac0f185490166003405a83ed069a06641d086ff029a06c41b8880f056a211413982830615005e0b68026801f00fc004800f002e1b143638251077e0ef4105822b0409005e0008017005600bc02c800f09820ef42d9800104b6000c26483c12e6a5a3443a986505a60efc2118390805f096c02184750bca03148d6862d01fa088c3d781f5038e02ac339402b801e000410580c5036d005e02c803f0012003c0158357041607dc0ed820f002e0becac696c3237e17642e98ba68057003c01783bf00a6000401783530b6600fc004805900560424b4f96c312a60e4c08e81c50fbe143c13b8095016620640cc804d175900be01f800900020164015802f0426095cb4682a92ace0b5a017c059007e0024000802b005d003e0078059007e002401980010056016c260805f0d6a1b1404182d92bbe0a5c0ea81492c3e1f843e7809b048d017e02c8001005600fc004805300b613045d7820f0086096c0db97352a3e1364095958d06de540202dc03f0012003c02c800100561304af0400f80b200fc00484c106a6003c1ab4059874a0004057800907025a3417c96f70bee0e9c0b68e71089601641da8147056e0a6a02cd68d05f202bc00480c506ba559c14d40538002009c000805300b20ebc2888e71074d01660298003025e01647d3829080b305ccac695df1f4e1f743ef80450526223440c973509a60a1c08e85b1038a2a1c0f58e71237e1cb43fb850d001a14544718a5502023b2a029c00300a60c3c0008057ad1a0dea029c003004501461ff8155077d00ae0b98026801f4b9c03583a68007000c00783528007003c015800300960ef402882d7050e0d5c02988c70fb60e8a029c6b909021e343e382a880a3003c10d8001009f5a3412b403b852e0552015c001008e002401b800f000600ec143825706a6011c00485352dee5a342fb82d7090206d4015403b801e086a015c9e10551003e0158001007e002400183af001e00ec1d6400f809e0ed401f800908e6003c24586430009003e1d283b7084614d417c81b5001d013e180804f075a00fc004803707fe02143f088cd0702000c1d784730a6a5bdc200968d0bee18d417c83b7090206d45b0404f807e002400183af00770e944f583b68057000400184730056122c01d8643000a19fc0228803005900ee01d8026808b08f4138403b807604ccb4683c08077059408e803b07fe02243ef8819008a5a340d28a87036d01160b28044805b0e24b46838c8057000c015811d008e00240b285350016577c0e287df01da02dc40c81eb150e1c7c1e7819d101900ae01385350006002c25f81652bbe1f743fa811d01aa21dc0168701038a02e417e87df10322a1c3ec807304160b6407681a703ee05242e881790e5a5e2a005c1ad05b5000e2db848908e6000c1d3803f001200ac1a9804f297659ec16b800b0779013e001821a801718dc25f803b08e61ae45a48a3f0426010c1ab800b14720b043ab80a70a720aa40ac82b707a5000e001804b801200fe0578000801f27bc14d4003807e012c4dd87df10321f743fa804f02ca04740818003001e0b6a001c001091216dcb3d8535035a2a1c0db83cf2dee01fc2ff80028097012c01f404f807e0df4025c16513761f7c40c8045870e0684116403f870200042db84732e6a1ba418e814f074a577c3f087df1182206401f82f906021b1c1da83b726062a1c537835c807f16dc23986e92dee0df401e8697043200641db40398b6206ba017ca032d3d004e009833104aa00bc363862d0c62178c399402f80265bdc0d280132dee0f0412a802f00265bdc19894ad0fc2230401c8a992ce6173c106862f008607d4bdc4039852e10ec25f93e507020e741be800705260e3401ac9eb036d00be00996f704ad006e040821b07120c3ca2d81168027004c013804100a608ec4cb801b046e01bc10d8389070e046c0a995470fbe2064543822c804f02bc00440138036) (ReplayFast.packedGroup 5 0x1015a002c002800700061b0c3218047001211d4006830f08020e1c1038024801b002c0038047001200340b6821a801b002c0038003097200341c4843904e2011c00480370ee10036003804700e20022005c005000e027c0014005800206dc0d2800700061b0c321848b008e002423a825700160014103802d13d60a4a005c00700060984245967b0b42011c004837b0b72132c21c802c8007002c0068007001e000c601400f801e0002001c00d000e011c00485a10b720044b9a802309b2161426a857d001e12e42658003137e0f3c1c9839b04560e5a001c0070d8e5cd42698055008e002400189972a2e007c0a7886310ea577c394811b106e1f72007c007008e0024001811f00350036005800f090e001c023800908ea000c11881e903b2300c00a82db0b6e0b5c00682e4801f14d400380470012000c00786c7180616dc05880330082004cb9a96f710c606d42ff81fb024229ec07584ff1252504451a400f800e011c004821b070e08b435d802a8017001c0238009034a095c1ce81b70d7600a2003c007002e00041c3800b2d1a0692003c001001e006400e8003000e012c01d80250d8a5a340108027005e00d413486bd034d00be1de86bd06ad009e18c86bd079d009610d8271045a27ac1c440218cfe50c43ef8819008a000c00381c3005a00840cf8a4702a602340c58b208043013c10d401d80320004007804b004a009c00e825105ae0b9416c800d0d7a00c200ec027004a012c00b81b5006200741de8319041627ac134401d804a009c00b81b5009600ec0408003005e004c01080fd0066007412d825d30b601b400196d305622b0c2808c54803b0104bcf979d00de1a6cbee801c8067000c020973500aa5bdc113861f0e665fd4a8f4021804201b4a1886330fc2173ca9040218c6e005c0da81cb00ba27fc25a887504ce142401081c90f1a083a018c003231a1c0c5ce8bf71a2e616c09189fe805f086c116802b884627bc15a4027804a11cc374839d08e61ba40dd8256804b012c001804108e61b2401297352dee17fc1f9951f094a50449df85251d36077a012c6b500550066000800f009600ec01b8473091216dc00c8025094e1ad4013802b84ae06dc1ce8029884627bc15040278b6e122423984a700621ad42918a7f0006010404097352dee13542ff83f30c2a547c01380292b92039c29c4029810211cc3ab9449056210bc01484711a3218d451c80cc8053038c1714027891216dc2918a7f08e6000c17592230636261c07294350c2100960078001003212242db852314fe000c020804b0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38174 : (runProg 6 (evenMask 217) (s38174,get4 s38174 0) p38174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h80 h85 h88 h98 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R (R (R Z6880 u4 4) u52 52) u128 128),(R u1 Z3 1)⟩,⟨Z896,Z4500,(R (R Z7320 u85 85) u88 88),Z896⟩,⟨(R u91 Z1585 91),Z5340,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2624,Z6162,Z2624,Z2624⟩⟩,⟨⟨Z247,Z3663,(R Z6960 u85 85),Z247⟩,⟨Z1100,Z4716,(R (R Z7432 u80 80) u88 88),Z1100⟩,⟨(R u37 Z1972 37),Z5518,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2811,Z6357,Z2811,Z2811⟩⟩,⟨⟨(R u27 Z518 27),Z3882,(R Z7068 u80 80),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5029,(R Z7585 u85 85),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5750,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2955 57),Z6654,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z705,Z4246,(R Z7187 u128 128),Z705⟩,⟨(R Z1494 u85 85),Z5165,(R Z7731 u128 128),(R Z1494 u85 85)⟩,⟨Z2412,(R Z6005 u4 4),Z2412,Z2412⟩,⟨(R Z3206 u128 128),(R Z6777 u4 4),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,Z6899,(R u65 Z27 65)⟩,⟨Z932,Z4544,(R Z7344 u35 35),Z932⟩,⟨Z1625,Z5422,Z1625,Z1625⟩,⟨Z2684,Z6213,Z2684,Z2684⟩⟩,⟨⟨(R Z323 u8 8),Z3752,(R Z6983 u35 35),(R Z323 u8 8)⟩,⟨Z1138,Z4914,(R Z7476 u80 80),Z1138⟩,⟨(R u104 (R u72 Z2052 72) 104),Z5566,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨Z2845,(R Z6429 u85 85),Z2845,Z2845⟩⟩,⟨⟨(R Z586 u4 4),Z4094,(R Z7094 u128 128),(R Z586 u4 4)⟩,⟨Z1357,Z5069,(R Z7630 u85 85),Z1357⟩,⟨(R u37 Z2296 37),Z5841,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6717 u4 4),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z729,Z4308,(R Z7221 u85 85),Z729⟩,⟨Z1513,Z5196,(R Z7833 u52 52),Z1513⟩,⟨Z2435,(R Z6024 u4 4),Z2435,Z2435⟩,⟨Z3265,(R (R Z6797 u4 4) u35 35),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R Z6919 u85 85),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4620,(R Z7387 u128 128),(R u91 Z982 91)⟩,⟨(R Z1812 u100 100),Z5455,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u37 Z2720 37),(R Z6277 u52 52),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,Z7025,(R u65 Z441 65)⟩,⟨Z1164,Z4959,(R (R Z7503 u35 35) u88 88),Z1164⟩,⟨(R u34 Z2135 34),Z5606,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2886,(R Z6473 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z648,Z4140,Z7123,Z648⟩,⟨(R u91 Z1389 91),Z5095,(R (R Z7674 u52 52) u88 88),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),(R Z5954 u4 4),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z6736 u4 4) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4374,Z7245,(R Z771 u80 80)⟩,⟨Z1534,Z5234,Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z6084,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,(R (R Z6818 u4 4) u88 88),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z139,Z3596,(R Z6941 u80 80),Z139⟩,⟨(R Z1037 u88 88),Z4662,(R Z7408 u80 80),(R Z1037 u88 88)⟩,⟨(R u101 Z1895 101),Z5486,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2778 u38 38),(R (R Z6314 u35 35) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z489,Z3858,(R Z7044 u35 35),Z489⟩,⟨Z1210,Z4993,(R Z7557 u52 52),Z1210⟩,⟨(R Z2221 u108 108),Z5721,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),Z6525,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z680,Z4186,(R Z7166 u128 128),Z680⟩,⟨(R u91 Z1423 91),Z5129,(R Z7702 u35 35),(R u91 Z1423 91)⟩,⟨Z2378,(R Z5974 u4 4),Z2378,Z2378⟩,⟨Z3173,(R Z6758 u4 4),Z3173,Z3173⟩⟩,⟨⟨(R Z798 u8 8),Z4420,Z7290,(R Z798 u8 8)⟩,⟨Z1550,Z5308,Z1550,Z1550⟩,⟨Z2574,(R Z6121 u88 88),Z2574,Z2574⟩,⟨Z3378,(R (R Z6851 u4 4) u35 35),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3449,Z6884,(R u1 Z10 1)⟩,⟨Z906,Z4518,(R Z7327 u85 85),Z906⟩,⟨(R u91 Z1592 91),Z5358,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R Z6167 u128 128),Z2632,Z2632⟩⟩,⟨⟨(R Z272 u38 38),Z3670,(R (R Z6967 u52 52) u85 85),(R Z272 u38 38)⟩,⟨Z1104,Z4724,(R (R Z7440 u52 52) u80 80),Z1104⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5527,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2828,Z6381,Z2828,Z2828⟩⟩,⟨⟨(R u91 Z544 91),Z3891,(R (R Z7073 u35 35) u80 80),(R u91 Z544 91)⟩,⟨Z1324,Z5039,(R (R (R Z7601 u35 35) u52 52) u85 85),Z1324⟩,⟨(R u44 Z2242 44),Z5793,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2975 121),Z6666,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z715,Z4256,(R Z7191 u80 80),Z715⟩,⟨(R Z1499 u85 85),Z5175,(R Z7784 u35 35),(R Z1499 u85 85)⟩,⟨Z2417,(R Z6010 u4 4),Z2417,Z2417⟩,⟨(R Z3210 u128 128),(R (R (R Z6781 u4 4) u80 80) u88 88),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,Z6903,(R u65 Z31 65)⟩,⟨Z936,Z4552,Z7350,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),Z5428,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2694 u100 100),(R Z6229 u128 128),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z352,Z3763,Z6989,Z352⟩,⟨(R (R Z1142 u85 85) u88 88),Z4923,(R Z7481 u80 80),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2086 u33 33),Z5578,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2853,(R Z6440 u85 85),Z2853,Z2853⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4106,(R (R Z7103 u52 52) u85 85),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1368 27),Z5073,(R Z7637 u88 88),(R u27 Z1368 27)⟩,⟨(R u101 Z2311 101),Z5857,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,(R (R Z6722 u4 4) u35 35),Z3052,Z3052⟩⟩,⟨⟨Z739,Z4324,(R Z7225 u85 85),Z739⟩,⟨Z1521,Z5211,(R Z7838 u52 52),Z1521⟩,⟨(R u44 Z2441 44),Z6030,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3269,(R Z6803 u4 4),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,Z6926,(R u65 Z69 65)⟩,⟨Z1000,Z4634,(R Z7391 u128 128),Z1000⟩,⟨Z1817,Z5461,Z1817,Z1817⟩,⟨(R u101 Z2738 101),Z6285,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z471,Z3821,(R Z7030 u128 128),Z471⟩,⟨Z1194,Z4965,(R Z7509 u88 88),Z1194⟩,⟨(R (R Z2165 u98 98) u108 108),Z5656,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6484 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z668,Z4156,(R Z7139 u35 35),Z668⟩,⟨(R u91 Z1393 91),Z5100,(R (R Z7678 u52 52) u88 88),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R Z5961 u4 4),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),(R Z6743 u4 4),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4388,(R Z7262 u35 35),(R Z775 u80 80)⟩,⟨Z1538,Z5251,Z1538,Z1538⟩,⟨(R u121 Z2529 121),Z6094,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3288,(R (R (R Z6825 u4 4) u52 52) u88 88),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3604,(R (R Z6945 u80 80) u128 128),(R u72 Z178 72)⟩,⟨Z1044,Z4670,(R (R Z7417 u80 80) u85 85),Z1044⟩,⟨(R u101 Z1899 101),Z5492,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2790,(R (R Z6333 u52 52) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z499,Z3862,Z7050,Z499⟩,⟨Z1219,Z4999,(R Z7565 u128 128),Z1219⟩,⟨(R u44 Z2226 44),Z5725,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2941 121),(R Z6579 u35 35),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z684,Z4204,Z7170,Z684⟩,⟨(R u91 Z1427 91),Z5136,(R Z7719 u52 52),(R u91 Z1427 91)⟩,⟨Z2382,(R (R Z5978 u4 4) u85 85),Z2382,Z2382⟩,⟨Z3179,(R Z6762 u4 4),Z3179,Z3179⟩⟩,⟨⟨(R Z802 u8 8),Z4442,(R (R Z7294 u80 80) u85 85),(R Z802 u8 8)⟩,⟨(R u27 Z1554 27),Z5318,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z6126,Z2585,Z2585⟩,⟨Z3385,(R (R (R Z6855 u4 4) u35 35) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z6888 u85 85),(R u65 Z19 65)⟩,⟨Z914,Z4526,(R Z7332 u88 88),Z914⟩,⟨Z1606,Z5370,Z1606,Z1606⟩,⟨Z2644,Z6177,Z2644,Z2644⟩⟩,⟨⟨(R u72 Z288 72),Z3732,(R Z6971 u88 88),(R u72 Z288 72)⟩,⟨Z1108,Z4732,(R (R Z7455 u35 35) u80 80),Z1108⟩,⟨(R u101 Z1996 101),Z5535,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2832,(R (R Z6401 u85 85) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R Z7079 u80 80),(R u91 Z554 91)⟩,⟨Z1345,Z5053,(R (R Z7619 u52 52) u85 85),Z1345⟩,⟨(R u37 Z2278 37),Z5807,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),Z6701,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4272,(R Z7199 u80 80),(R Z719 u80 80)⟩,⟨Z1504,Z5187,(R Z7788 u35 35),Z1504⟩,⟨Z2424,(R (R Z6014 u4 4) u52 52),Z2424,Z2424⟩,⟨Z3234,(R (R Z6788 u4 4) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z6911,Z35⟩,⟨(R u91 Z964 91),Z4600,(R (R Z7366 u35 35) u52 52),(R u91 Z964 91)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5432,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2698 u100 100),(R Z6241 u85 85),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3786,(R Z7004 u35 35),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1147 u88 88),Z4930,(R Z7486 u80 80),(R Z1147 u88 88)⟩,⟨(R u121 Z2106 121),Z5584,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2857,(R (R Z6446 u85 85) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z618,Z4114,(R (R Z7109 u35 35) u88 88),Z618⟩,⟨(R u91 Z1380 91),Z5081,(R Z7641 u88 88),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),Z5870,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3100 u128 128),(R Z6728 u4 4),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z750,Z4344,(R Z7232 u88 88),Z750⟩,⟨Z1525,Z5216,(R Z7843 u52 52),Z1525⟩,⟨(R u44 Z2448 44),(R Z6044 u80 80),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3273,(R (R Z6807 u4 4) u85 85),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z6930,(R u65 Z116 65)⟩,⟨Z1018,Z4642,Z7395,Z1018⟩,⟨(R u37 Z1885 37),Z5474,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2755,(R (R Z6297 u80 80) u85 85),Z2755,Z2755⟩⟩,⟨⟨Z480,Z3829,Z7034,Z480⟩,⟨(R (R Z1198 u85 85) u88 88),Z4972,(R Z7518 u52 52),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5660,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z6489 u88 88) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z672,Z4164,(R Z7143 u35 35),Z672⟩,⟨(R u27 Z1397 27),Z5106,(R (R Z7682 u52 52) u88 88),(R u27 Z1397 27)⟩,⟨Z2365,(R Z5966 u4 4),Z2365,Z2365⟩,⟨(R u121 Z3149 121),(R (R Z6747 u4 4) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z781,Z4404,Z7280,Z781⟩,⟨Z1542,Z5264,Z1542,Z1542⟩,⟨(R u34 Z2547 34),Z6105,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3327,(R (R Z6830 u4 4) u35 35),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z194,Z3620,(R Z6950 u35 35),Z194⟩,⟨Z1066,Z4684,(R (R Z7421 u80 80) u85 85),Z1066⟩,⟨(R u101 Z1904 101),Z5500,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2797,(R Z6341 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z504,Z3873,(R Z7055 u85 85),Z504⟩,⟨(R Z1225 u8 8),Z5008,(R (R Z7573 u85 85) u88 88),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),Z5734,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2945 121),(R Z6590 u35 35),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z688,Z4222,(R Z7175 u85 85),Z688⟩,⟨Z1447,Z5142,(R Z7723 u52 52),Z1447⟩,⟨Z2401,(R (R Z5984 u4 4) u88 88),Z2401,Z2401⟩,⟨Z3192,(R (R Z6766 u4 4) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u1 Z842 1),Z4460,(R Z7301 u80 80),(R u1 Z842 1)⟩,⟨(R u27 Z1564 27),Z5326,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2591 u98 98),Z6146,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3412,(R Z6872 u4 4),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,Z6895,(R u65 Z23 65)⟩,⟨Z926,Z4536,(R (R Z7339 u52 52) u88 88),Z926⟩,⟨Z1620,Z5388,Z1620,Z1620⟩,⟨Z2677,(R Z6185 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z317,Z3746,(R (R Z6978 u52 52) u88 88),Z317⟩,⟨Z1112,Z4908,(R (R Z7459 u35 35) u80 80),Z1112⟩,⟨(R u101 Z2000 101),Z5540,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2839,(R (R Z6414 u35 35) u85 85),Z2839,Z2839⟩⟩,⟨⟨Z560,Z4078,(R Z7086 u35 35),Z560⟩,⟨Z1352,Z5062,(R Z7625 u85 85),Z1352⟩,⟨(R u37 Z2287 37),Z5816,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6713 u4 4),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4292,Z7212,Z724⟩,⟨Z1509,Z5191,(R (R (R Z7793 u35 35) u52 52) u128 128),Z1509⟩,⟨Z2431,(R Z6018 u4 4),Z2431,Z2431⟩,⟨(R Z3258 u128 128),(R (R (R Z6792 u4 4) u80 80) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,Z6915,(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z4610,Z7383,(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5448,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2710 37),(R Z6257 u35 35),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3810,(R (R Z7008 u35 35) u128 128),(R u1 Z415 1)⟩,⟨Z1154,Z4952,(R Z7495 u85 85),Z1154⟩,⟨(R u44 (R u34 Z2128 34) 44),Z5596,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2863,(R (R Z6457 u35 35) u88 88),Z2863,Z2863⟩⟩,⟨⟨Z642,Z4122,(R Z7115 u88 88),Z642⟩,⟨(R u91 Z1384 91),Z5089,(R (R (R Z7656 u35 35) u52 52) u88 88),(R u91 Z1384 91)⟩,⟨Z2341,Z5910,Z2341,Z2341⟩,⟨Z3105,(R Z6732 u4 4),Z3105,Z3105⟩⟩,⟨⟨Z765,Z4360,(R Z7236 u88 88),Z765⟩,⟨Z1529,Z5228,(R (R Z7850 u52 52) u128 128),Z1529⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6052 u85 85),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3277,(R (R (R Z6814 u4 4) u52 52) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R (R Z6934 u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z1030,Z4652,(R (R Z7399 u80 80) u88 88),Z1030⟩,⟨(R u101 Z1891 101),Z5479,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2771,(R (R Z6302 u80 80) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z484,Z3837,(R Z7038 u80 80),Z484⟩,⟨Z1203,Z4982,(R Z7537 u35 35),Z1203⟩,⟨Z2214,Z5684,Z2214,Z2214⟩,⟨(R u121 Z2933 121),(R Z6497 u35 35),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z676,Z4178,(R Z7162 u128 128),Z676⟩,⟨(R u27 Z1401 27),Z5112,(R (R Z7686 u88 88) u128 128),(R u27 Z1401 27)⟩,⟨Z2371,(R (R Z5970 u4 4) u80 80),Z2371,Z2371⟩,⟨Z3160,(R (R Z6751 u4 4) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z789,Z4412,(R Z7286 u128 128),Z789⟩,⟨Z1546,Z5288,Z1546,Z1546⟩,⟨(R u34 Z2561 34),Z6113,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3372,(R Z6836 u4 4),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3637,Z6956,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1096,Z4704,(R (R Z7428 u80 80) u88 88),Z1096⟩,⟨(R u101 Z1939 101),Z5508,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,(R Z6349 u85 85),Z2803,Z2803⟩⟩,⟨⟨Z509,Z3877,(R Z7064 u52 52),Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5025,(R (R (R Z7577 u85 85) u88 88) u128 128),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5746,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2950 57),(R (R Z6597 u35 35) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z694,Z4238,Z7183,Z694⟩,⟨Z1470,Z5147,(R Z7727 u52 52),Z1470⟩,⟨Z2406,(R (R Z5993 u4 4) u35 35),Z2406,Z2406⟩,⟨Z3202,(R Z6773 u4 4),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z872 65),Z4480,(R Z7308 u88 88),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z5331,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2616 u52 52),(R Z6154 u52 52),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3418,(R Z6876 u4 4),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z6881 u4 4),(R u1 Z5 1)⟩,⟨Z898,Z4504,(R Z7321 u85 85),Z898⟩,⟨(R u91 Z1586 91),Z5341,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2626,Z6164,Z2626,Z2626⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3665,(R (R Z6962 u35 35) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨Z1101,Z4718,(R (R (R Z7433 u80 80) u88 88) u128 128),Z1101⟩,⟨(R u37 Z1973 37),Z5519,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,(R Z6365 u35 35),Z2815,Z2815⟩⟩,⟨⟨(R u27 Z522 27),Z3883,(R (R Z7069 u80 80) u85 85),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5032,(R (R Z7587 u85 85) u128 128),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2239 44),Z5751,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2956 57),(R Z6657 u52 52),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z706,Z4248,(R Z7188 u80 80),Z706⟩,⟨(R Z1495 u85 85),Z5171,(R Z7732 u128 128),(R Z1495 u85 85)⟩,⟨Z2414,(R Z6006 u4 4),Z2414,Z2414⟩,⟨(R Z3207 u128 128),(R (R Z6778 u4 4) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3508,(R Z6900 u128 128),(R u65 Z28 65)⟩,⟨Z933,Z4546,Z7347,Z933⟩,⟨Z1626,Z5424,Z1626,Z1626⟩,⟨Z2686,(R Z6217 u52 52),Z2686,Z2686⟩⟩,⟨⟨(R Z324 u8 8),Z3754,Z6986,(R Z324 u8 8)⟩,⟨Z1139,Z4920,(R Z7477 u80 80),Z1139⟩,⟨(R u104 (R u72 Z2053 72) 104),Z5569,(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨Z2847,(R (R Z6433 u52 52) u85 85),Z2847,Z2847⟩⟩,⟨⟨Z593,Z4096,(R (R Z7095 u85 85) u88 88),Z593⟩,⟨Z1358,Z5070,(R (R Z7631 u85 85) u128 128),Z1358⟩,⟨(R u101 Z2304 101),Z5847,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6718 u4 4) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z732,Z4312,(R Z7222 u85 85),Z732⟩,⟨Z1515,Z5197,Z7834,Z1515⟩,⟨(R u44 Z2436 44),(R (R Z6025 u4 4) u128 128),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3266,(R Z6800 u4 4),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R Z6920 u88 88),(R u65 Z64 65)⟩,⟨Z985,Z4622,(R Z7388 u52 52),Z985⟩,⟨(R Z1813 u100 100),Z5456,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u101 Z2729 101),Z6281,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R Z7026 u128 128),(R u65 Z443 65)⟩,⟨Z1168,Z4962,(R Z7506 u88 88),Z1168⟩,⟨Z2150,Z5607,Z2150,Z2150⟩,⟨(R u104 Z2888 104),(R (R Z6477 u52 52) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z650,Z4146,(R Z7124 u52 52),Z650⟩,⟨(R u91 Z1390 91),Z5096,(R Z7675 u88 88),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R Z5956 u4 4),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),(R Z6737 u4 4),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4378,Z7246,(R Z772 u80 80)⟩,⟨Z1535,Z5235,Z1535,Z1535⟩,⟨(R u121 Z2519 121),(R Z6086 u52 52),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3282,(R (R (R Z6820 u4 4) u35 35) u88 88),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3598,(R (R Z6942 u52 52) u80 80),(R u72 Z172 72)⟩,⟨(R Z1038 u88 88),Z4664,(R Z7409 u80 80),(R Z1038 u88 88)⟩,⟨(R u101 Z1896 101),Z5487,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2781,(R (R Z6315 u35 35) u80 80),Z2781,Z2781⟩⟩,⟨⟨Z496,Z3859,Z7047,Z496⟩,⟨Z1212,Z4994,(R Z7561 u52 52),Z1212⟩,⟨Z2222,Z5722,Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z6526,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z681,Z4190,(R Z7167 u52 52),Z681⟩,⟨(R u91 Z1424 91),Z5131,(R Z7703 u35 35),(R u91 Z1424 91)⟩,⟨Z2379,(R Z5975 u4 4),Z2379,Z2379⟩,⟨Z3174,(R Z6759 u4 4),Z3174,Z3174⟩⟩,⟨⟨(R Z799 u8 8),Z4424,(R Z7291 u128 128),(R Z799 u8 8)⟩,⟨Z1551,Z5312,Z1551,Z1551⟩,⟨Z2578,(R Z6122 u88 88),Z2578,Z2578⟩,⟨Z3380,(R (R (R Z6852 u4 4) u35 35) u52 52),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z6885,(R u1 Z12 1)⟩,⟨Z908,Z4520,(R Z7329 u85 85),Z908⟩,⟨(R u91 Z1596 91),Z5361,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,(R Z6168 u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z284 72),Z3701,(R Z6968 u85 85),(R u72 Z284 72)⟩,⟨Z1105,Z4726,(R Z7441 u80 80),Z1105⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5529,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2829,Z6390,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z546 91),Z4050,(R Z7076 u80 80),(R u91 Z546 91)⟩,⟨Z1329,Z5043,(R (R Z7602 u35 35) u85 85),Z1329⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5796,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2976 121),Z6668,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z716,Z4258,(R Z7196 u80 80),Z716⟩,⟨Z1500,Z5176,(R Z7785 u35 35),Z1500⟩,⟨Z2418,(R Z6011 u4 4),Z2418,Z2418⟩,⟨Z3211,(R (R Z6782 u4 4) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,(R Z6905 u88 88),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4592,Z7351,(R u27 Z941 27)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5429,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2695,(R Z6230 u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3769,Z6990,(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4925,(R (R Z7483 u52 52) u80 80),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5579,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,(R Z6441 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4108,(R Z7104 u85 85),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1377 27),Z5074,(R Z7638 u88 88),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z5862,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3064 44),(R Z6725 u4 4),(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z742,Z4326,(R (R Z7226 u85 85) u128 128),Z742⟩,⟨Z1522,Z5213,(R (R Z7839 u52 52) u128 128),Z1522⟩,⟨(R u44 Z2442 44),Z6032,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3270,(R Z6804 u4 4),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z6927,Z88⟩,⟨(R Z1011 u52 52),Z4636,(R Z7392 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1879 37),Z5462,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R Z6289 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z472,Z3823,(R Z7031 u52 52),Z472⟩,⟨(R (R Z1195 u85 85) u88 88),Z4967,(R Z7510 u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2166 u108 108),Z5657,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2918 57),(R Z6485 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z669,Z4158,(R Z7140 u35 35),Z669⟩,⟨Z1394,Z5101,(R Z7679 u88 88),Z1394⟩,⟨Z2356,(R Z5962 u4 4),Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R (R Z6744 u4 4) u52 52),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z776,Z4394,(R Z7263 u35 35),Z776⟩,⟨Z1539,Z5253,Z1539,Z1539⟩,⟨(R u121 Z2532 121),Z6096,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3317,(R (R Z6826 u4 4) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3613,(R Z6946 u85 85),(R u72 Z179 72)⟩,⟨Z1046,Z4672,(R (R Z7418 u80 80) u85 85),Z1046⟩,⟨(R u101 Z1901 101),Z5493,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,(R (R Z6334 u52 52) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z500,Z3864,Z7051,Z500⟩,⟨(R Z1222 u8 8),Z5000,(R (R Z7567 u85 85) u88 88),(R Z1222 u8 8)⟩,⟨(R u44 Z2227 44),Z5729,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2942 121),(R Z6581 u35 35),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z685,Z4206,(R Z7171 u128 128),Z685⟩,⟨(R u91 Z1428 91),Z5139,Z7720,(R u91 Z1428 91)⟩,⟨Z2388,(R (R Z5981 u4 4) u88 88),Z2388,Z2388⟩,⟨Z3180,(R (R Z6763 u4 4) u128 128),Z3180,Z3180⟩⟩,⟨⟨(R Z803 u8 8),Z4444,(R (R Z7295 u80 80) u88 88),(R Z803 u8 8)⟩,⟨(R u27 Z1558 27),Z5320,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u98 98),(R Z6133 u35 35),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3386,(R Z6869 u4 4),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R Z6889 u88 88),(R u65 Z20 65)⟩,⟨Z918,Z4528,(R (R Z7334 u35 35) u88 88),Z918⟩,⟨Z1614,Z5371,Z1614,Z1614⟩,⟨Z2646,Z6179,Z2646,Z2646⟩⟩,⟨⟨(R u72 Z289 72),Z3742,(R (R Z6973 u35 35) u88 88),(R u72 Z289 72)⟩,⟨Z1109,Z4904,(R (R Z7456 u35 35) u80 80),Z1109⟩,⟨(R u101 Z1997 101),Z5536,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2833,(R (R Z6402 u85 85) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z555 91),Z4066,(R Z7080 u80 80),(R u91 Z555 91)⟩,⟨Z1347,Z5058,(R Z7620 u85 85),Z1347⟩,⟨(R u37 Z2281 37),Z5811,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2980 121),Z6702,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4280,(R Z7200 u80 80),(R Z720 u80 80)⟩,⟨Z1505,Z5188,(R Z7789 u35 35),Z1505⟩,⟨Z2427,(R (R Z6015 u4 4) u52 52),Z2427,Z2427⟩,⟨Z3237,(R (R (R Z6789 u4 4) u52 52) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z6912,(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z4604,(R Z7367 u35 35),(R u91 Z967 91)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5441,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2699 u100 100),(R Z6242 u85 85),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z406,Z3787,(R (R Z7005 u35 35) u52 52),Z406⟩,⟨Z1148,Z4933,(R (R Z7487 u80 80) u128 128),Z1148⟩,⟨Z2112,Z5587,Z2112,Z2112⟩,⟨Z2858,(R Z6449 u88 88),Z2858,Z2858⟩⟩,⟨⟨Z621,Z4116,(R Z7112 u88 88),Z621⟩,⟨(R u91 Z1381 91),Z5084,(R (R Z7642 u88 88) u128 128),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z5871,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6729 u4 4),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z761,Z4348,(R Z7233 u88 88),Z761⟩,⟨Z1526,Z5221,Z7846,Z1526⟩,⟨Z2451,Z6046,Z2451,Z2451⟩,⟨Z3274,(R (R (R Z6809 u4 4) u35 35) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R Z6931 u128 128),(R u65 Z117 65)⟩,⟨Z1019,Z4644,(R Z7396 u128 128),Z1019⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5475,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2760,(R (R Z6298 u80 80) u85 85),Z2760,Z2760⟩⟩,⟨⟨Z481,Z3830,(R Z7035 u128 128),Z481⟩,⟨(R Z1199 u88 88),Z4975,Z7519,(R Z1199 u88 88)⟩,⟨Z2170,Z5661,Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R (R Z6490 u88 88) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z673,Z4168,(R (R Z7144 u35 35) u128 128),Z673⟩,⟨(R u27 Z1398 27),Z5108,(R (R Z7683 u52 52) u88 88),(R u27 Z1398 27)⟩,⟨Z2367,(R Z5967 u4 4),Z2367,Z2367⟩,⟨(R u121 Z3150 121),(R Z6748 u4 4),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z783,Z4406,Z7281,Z783⟩,⟨Z1543,Z5265,Z1543,Z1543⟩,⟨(R u34 Z2551 34),Z6106,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3337,(R Z6833 u4 4),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3632,Z6953,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1067,Z4688,(R (R (R Z7422 u80 80) u85 85) u128 128),Z1067⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5503,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2800,(R Z6342 u80 80),Z2800,Z2800⟩⟩,⟨⟨Z506,Z3874,(R Z7056 u88 88),Z506⟩,⟨(R Z1227 u8 8),Z5010,(R (R (R Z7574 u52 52) u85 85) u88 88),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5735,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2946,(R Z6593 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z689,Z4226,(R Z7176 u88 88),Z689⟩,⟨Z1455,Z5144,Z7724,Z1455⟩,⟨Z2403,(R Z5985 u4 4),Z2403,Z2403⟩,⟨Z3193,(R (R Z6767 u4 4) u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u1 Z849 1),Z4464,(R (R Z7303 u52 52) u80 80),(R u1 Z849 1)⟩,⟨(R u27 Z1565 27),Z5327,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2592 u98 98),Z6149,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3413,(R (R Z6873 u4 4) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3475,Z6896,(R u65 Z24 65)⟩,⟨Z929,Z4538,(R Z7340 u88 88),Z929⟩,⟨Z1621,Z5401,Z1621,Z1621⟩,⟨Z2678,Z6189,Z2678,Z2678⟩⟩,⟨⟨Z320,Z3747,(R Z6979 u88 88),Z320⟩,⟨Z1113,Z4909,(R (R (R Z7460 u35 35) u80 80) u128 128),Z1113⟩,⟨(R u104 Z2045 104),Z5552,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2840,(R Z6425 u85 85),Z2840,Z2840⟩⟩,⟨⟨Z565,Z4080,Z7090,Z565⟩,⟨Z1353,Z5064,(R (R Z7627 u52 52) u85 85),Z1353⟩,⟨(R u37 Z2290 37),Z5820,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6714 u4 4),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z725,Z4298,(R (R Z7215 u85 85) u88 88),Z725⟩,⟨Z1510,Z5192,(R Z7794 u35 35),Z1510⟩,⟨Z2432,(R Z6019 u4 4),Z2432,Z2432⟩,⟨(R Z3259 u128 128),(R (R Z6793 u4 4) u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3546,(R Z6916 u128 128),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z977 91),Z4612,(R Z7384 u52 52),(R u91 Z977 91)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5451,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u37 Z2714 37),Z6269,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3811,Z7022,(R u1 Z424 1)⟩,⟨Z1155,Z4953,(R (R Z7497 u52 52) u85 85),Z1155⟩,⟨(R u44 Z2130 44),Z5599,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2868,(R (R Z6458 u35 35) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z643,Z4126,(R Z7116 u88 88),Z643⟩,⟨(R u91 Z1385 91),Z5090,(R (R Z7657 u35 35) u88 88),(R u91 Z1385 91)⟩,⟨Z2342,(R Z5918 u35 35),Z2342,Z2342⟩,⟨(R u57 Z3106 57),(R (R Z6733 u4 4) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,Z4362,(R (R Z7237 u88 88) u128 128),Z766⟩,⟨Z1530,Z5229,(R Z7852 u128 128),Z1530⟩,⟨(R u57 Z2490 57),(R Z6054 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3278,(R (R Z6815 u4 4) u85 85),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z6935 u80 80),(R u65 Z127 65)⟩,⟨Z1031,Z4654,(R Z7405 u80 80),Z1031⟩,⟨(R u101 Z1892 101),Z5480,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2774 u38 38),(R (R Z6304 u80 80) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z485,Z3839,Z7039,Z485⟩,⟨Z1205,Z4984,(R (R Z7538 u35 35) u128 128),Z1205⟩,⟨(R Z2217 u108 108),Z5690,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),Z6509,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z677,Z4180,(R Z7163 u52 52),Z677⟩,⟨(R u27 Z1403 27),Z5115,(R (R Z7687 u88 88) u128 128),(R u27 Z1403 27)⟩,⟨Z2374,(R (R Z5971 u4 4) u80 80),Z2374,Z2374⟩,⟨Z3166,(R (R Z6752 u4 4) u88 88),Z3166,Z3166⟩⟩,⟨⟨Z790,Z4414,(R Z7287 u52 52),Z790⟩,⟨Z1547,Z5297,Z1547,Z1547⟩,⟨(R Z2563 u52 52),Z6114,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3373,(R Z6837 u4 4),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3639,Z6957,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1097,Z4710,(R (R Z7429 u80 80) u88 88),Z1097⟩,⟨(R u101 Z1940 101),Z5509,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R Z6350 u85 85),Z2804,Z2804⟩⟩,⟨⟨Z510,Z3879,Z7065,Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5026,(R (R Z7579 u35 35) u85 85),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2235 44),Z5747,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2951 57),(R (R Z6598 u35 35) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z702,Z4240,(R Z7184 u52 52),Z702⟩,⟨Z1476,Z5158,(R Z7728 u52 52),Z1476⟩,⟨Z2407,(R (R Z5994 u4 4) u35 35),Z2407,Z2407⟩,⟨Z3203,(R Z6774 u4 4),Z3203,Z3203⟩⟩,⟨⟨(R Z878 u85 85),Z4486,Z7314,(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),Z5333,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2618 u35 35) u52 52),Z6158,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3420,(R (R Z6877 u4 4) u128 128),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R (R Z6882 u4 4) u128 128),(R u1 Z6 1)⟩,⟨Z901,Z4506,(R (R Z7323 u35 35) u85 85),Z901⟩,⟨(R u91 Z1590 91),Z5350,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,(R Z6165 u128 128),Z2627,Z2627⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3666,(R Z6965 u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1102,Z4720,(R Z7438 u80 80),Z1102⟩,⟨(R u37 Z1974 37),Z5521,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,(R Z6366 u35 35),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z531 27),Z3885,(R (R Z7070 u80 80) u88 88),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5033,(R (R Z7599 u35 35) u85 85),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5752,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2973 121),(R Z6660 u52 52),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,Z4250,(R (R Z7189 u80 80) u85 85),Z707⟩,⟨Z1496,Z5172,(R Z7782 u35 35),Z1496⟩,⟨Z2415,(R Z6007 u4 4),Z2415,Z2415⟩,⟨(R Z3208 u128 128),(R (R Z6779 u4 4) u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3509,Z6901,(R u65 Z29 65)⟩,⟨Z934,Z4548,Z7348,Z934⟩,⟨Z1627,Z5425,Z1627,Z1627⟩,⟨Z2688,Z6221,Z2688,Z2688⟩⟩,⟨⟨(R u72 Z332 72),Z3756,Z6987,(R u72 Z332 72)⟩,⟨Z1140,Z4921,(R (R Z7479 u52 52) u80 80),Z1140⟩,⟨(R u104 (R u72 Z2057 72) 104),Z5570,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2850,(R (R Z6434 u52 52) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z605,Z4100,(R (R Z7098 u35 35) u85 85),Z605⟩,⟨(R u27 Z1362 27),Z5071,(R (R Z7632 u85 85) u128 128),(R u27 Z1362 27)⟩,⟨(R u101 Z2307 101),Z5848,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6719 u4 4) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z733,Z4314,(R (R Z7223 u52 52) u85 85),Z733⟩,⟨Z1516,Z5204,Z7835,Z1516⟩,⟨Z2438,(R (R Z6026 u4 4) u128 128),Z2438,Z2438⟩,⟨Z3267,(R Z6801 u4 4),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,Z6921,(R u65 Z66 65)⟩,⟨Z989,Z4624,Z7389,Z989⟩,⟨(R Z1814 u100 100),Z5457,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u101 Z2732 101),Z6282,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3818,(R Z7027 u52 52),(R u65 Z450 65)⟩,⟨Z1173,Z4963,(R Z7507 u88 88),Z1173⟩,⟨Z2162,Z5621,Z2162,Z2162⟩,⟨(R u104 Z2891 104),(R (R Z6478 u52 52) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z665,Z4148,Z7125,Z665⟩,⟨(R u91 Z1391 91),Z5098,(R Z7676 u88 88),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R Z5957 u4 4),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z6739 u4 4) u35 35),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4380,(R Z7259 u35 35),(R Z773 u80 80)⟩,⟨Z1536,Z5236,Z1536,Z1536⟩,⟨(R u121 Z2523 121),Z6090,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3283,(R (R Z6823 u4 4) u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3602,(R Z6943 u80 80),(R u72 Z173 72)⟩,⟨(R Z1040 u88 88),Z4666,(R (R (R Z7411 u80 80) u85 85) u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1897 101),Z5488,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2783,(R Z6325 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z497,Z3860,Z7048,Z497⟩,⟨Z1214,Z4995,(R Z7562 u52 52),Z1214⟩,⟨(R u44 Z2224 44),Z5723,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2939 121),(R Z6577 u35 35),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z682,Z4194,(R Z7168 u52 52),Z682⟩,⟨(R u91 Z1425 91),Z5133,(R (R Z7704 u35 35) u128 128),(R u91 Z1425 91)⟩,⟨Z2380,(R Z5976 u4 4),Z2380,Z2380⟩,⟨Z3175,(R (R Z6760 u4 4) u52 52),Z3175,Z3175⟩⟩,⟨⟨Z800,Z4428,(R Z7292 u128 128),Z800⟩,⟨Z1552,Z5315,Z1552,Z1552⟩,⟨Z2580,(R Z6124 u88 88),Z2580,Z2580⟩,⟨Z3382,(R (R Z6853 u4 4) u35 35),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R Z6886 u80 80),(R u1 Z15 1)⟩,⟨Z910,Z4522,(R Z7330 u85 85),Z910⟩,⟨(R u91 Z1597 91),Z5364,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2641,Z6169,Z2641,Z2641⟩⟩,⟨⟨(R u72 Z285 72),Z3727,(R Z6969 u85 85),(R u72 Z285 72)⟩,⟨Z1106,Z4728,(R Z7442 u80 80),Z1106⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5530,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2830,Z6394,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z548 91),Z4052,(R Z7077 u80 80),(R u91 Z548 91)⟩,⟨Z1330,Z5051,(R (R Z7603 u35 35) u85 85),Z1330⟩,⟨(R u44 Z2246 44),Z5799,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2977 121),Z6678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z717,Z4264,(R Z7197 u80 80),Z717⟩,⟨Z1501,Z5177,(R (R Z7786 u35 35) u128 128),Z1501⟩,⟨Z2420,(R Z6012 u4 4),Z2420,Z2420⟩,⟨Z3219,(R (R (R Z6784 u4 4) u35 35) u80 80),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,Z6906,(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z4594,(R Z7364 u35 35),(R u27 Z945 27)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5430,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2696 u100 100),(R Z6233 u80 80),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3780,(R Z6991 u128 128),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4926,(R (R Z7484 u52 52) u80 80),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5581,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,(R Z6442 u85 85),Z2855,Z2855⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4110,(R (R Z7106 u85 85) u128 128),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1378 91),Z5077,(R (R Z7639 u52 52) u88 88),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z5863,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3074 u52 52),(R Z6726 u4 4),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z747,Z4328,(R Z7227 u88 88),Z747⟩,⟨Z1523,Z5214,Z7840,Z1523⟩,⟨Z2445,Z6038,Z2445,Z2445⟩,⟨Z3271,(R (R Z6805 u4 4) u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R Z6928 u52 52),(R u1 Z99 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4638,(R Z7393 u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u37 Z1880 37),Z5463,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),(R Z6293 u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z475,Z3824,(R Z7032 u52 52),Z475⟩,⟨(R (R Z1196 u85 85) u88 88),Z4968,(R (R Z7511 u88 88) u128 128),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5658,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),(R Z6486 u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z670,Z4160,(R (R Z7141 u35 35) u52 52),Z670⟩,⟨(R u27 Z1395 27),Z5103,(R Z7680 u88 88),(R u27 Z1395 27)⟩,⟨Z2358,(R Z5963 u4 4),Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R Z6745 u4 4),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z778,Z4396,(R (R Z7264 u35 35) u128 128),Z778⟩,⟨Z1540,Z5255,Z1540,Z1540⟩,⟨Z2537,(R Z6098 u128 128),Z2537,Z2537⟩,⟨Z3321,(R (R Z6827 u4 4) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3614,(R Z6947 u88 88),(R u72 Z184 72)⟩,⟨Z1063,Z4676,(R (R (R Z7419 u52 52) u80 80) u85 85),Z1063⟩,⟨(R u101 Z1902 101),Z5496,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2793,(R Z6338 u80 80),Z2793,Z2793⟩⟩,⟨⟨Z501,Z3866,(R Z7052 u128 128),Z501⟩,⟨Z1223,Z5003,(R (R (R Z7569 u35 35) u85 85) u88 88),Z1223⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5731,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2943 121),(R (R Z6585 u35 35) u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z686,Z4210,(R Z7172 u128 128),Z686⟩,⟨(R u91 Z1429 91),Z5140,Z7721,(R u91 Z1429 91)⟩,⟨Z2389,(R (R Z5982 u4 4) u88 88),Z2389,Z2389⟩,⟨Z3181,(R (R Z6764 u4 4) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z830,Z4448,(R Z7296 u80 80),Z830⟩,⟨(R u27 Z1559 27),Z5323,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2589,(R Z6135 u35 35),Z2589,Z2589⟩,⟨Z3388,(R (R Z6870 u4 4) u52 52),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z6890,(R u65 Z21 65)⟩,⟨Z921,Z4530,(R Z7337 u88 88),Z921⟩,⟨Z1615,Z5372,Z1615,Z1615⟩,⟨Z2674,(R Z6181 u85 85),Z2674,Z2674⟩⟩,⟨⟨Z298,Z3743,(R Z6976 u88 88),Z298⟩,⟨Z1110,Z4906,(R (R (R Z7457 u35 35) u52 52) u80 80),Z1110⟩,⟨(R u101 Z1998 101),Z5537,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2834,(R Z6405 u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z557 91),Z4072,(R (R Z7081 u80 80) u128 128),(R u91 Z557 91)⟩,⟨Z1350,Z5059,(R Z7621 u85 85),Z1350⟩,⟨(R u37 Z2284 37),Z5812,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2981 121),(R Z6706 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4286,(R Z7203 u88 88),(R Z721 u80 80)⟩,⟨Z1506,Z5189,(R (R Z7790 u35 35) u128 128),Z1506⟩,⟨Z2429,(R (R Z6016 u4 4) u52 52),Z2429,Z2429⟩,⟨Z3251,(R (R Z6790 u4 4) u80 80),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R Z6913 u52 52),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z4606,(R Z7368 u35 35),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5443,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2700,(R Z6245 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z408 1),Z3789,(R Z7006 u35 35),(R u1 Z408 1)⟩,⟨Z1151,Z4940,(R (R Z7488 u80 80) u128 128),Z1151⟩,⟨Z2117,Z5591,Z2117,Z2117⟩,⟨Z2859,(R Z6450 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z639,Z4118,(R Z7113 u88 88),Z639⟩,⟨(R u91 Z1382 91),Z5086,(R (R Z7654 u35 35) u88 88),(R u91 Z1382 91)⟩,⟨Z2329,Z5872,Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R (R Z6730 u4 4) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z763,Z4354,(R (R Z7234 u52 52) u88 88),Z763⟩,⟨Z1527,Z5224,(R Z7847 u128 128),Z1527⟩,⟨(R u44 Z2454 44),Z6048,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3275,(R (R Z6812 u4 4) u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z6932 u80 80),(R u65 Z118 65)⟩,⟨Z1025,Z4646,(R Z7397 u128 128),Z1025⟩,⟨(R u101 Z1889 101),Z5477,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2762,(R (R Z6299 u80 80) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z482,Z3833,(R Z7036 u128 128),Z482⟩,⟨(R Z1200 u85 85),Z4979,Z7520,(R Z1200 u85 85)⟩,⟨Z2207,Z5662,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R (R Z6491 u88 88) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z674,Z4174,(R Z7159 u52 52),Z674⟩,⟨(R u27 Z1399 27),Z5109,(R (R (R Z7684 u52 52) u88 88) u128 128),(R u27 Z1399 27)⟩,⟨Z2368,(R Z5968 u4 4),Z2368,Z2368⟩,⟨Z3155,(R (R Z6749 u4 4) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z784,Z4408,(R Z7283 u52 52),Z784⟩,⟨Z1544,Z5267,Z1544,Z1544⟩,⟨(R u34 Z2558 34),(R Z6109 u80 80),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3339,(R Z6834 u4 4),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3633,Z6954,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1068,Z4692,(R (R Z7423 u80 80) u88 88),Z1068⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5506,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2801,(R Z6344 u80 80),Z2801,Z2801⟩⟩,⟨⟨Z507,Z3875,(R Z7059 u35 35),Z507⟩,⟨Z1254,Z5021,(R (R Z7575 u85 85) u88 88),Z1254⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5736,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2947 57),(R Z6594 u35 35),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z690,Z4228,(R Z7179 u35 35),Z690⟩,⟨Z1467,Z5145,Z7725,Z1467⟩,⟨Z2404,(R Z5986 u4 4),Z2404,Z2404⟩,⟨Z3194,(R Z6768 u4 4),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z859 65),Z4468,(R Z7304 u80 80),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z5328,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2593 u98 98),Z6150,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3415,(R (R Z6874 u4 4) u52 52),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z6897 u52 52),(R u65 Z25 65)⟩,⟨Z930,Z4540,(R Z7341 u88 88),Z930⟩,⟨Z1622,Z5419,Z1622,Z1622⟩,⟨Z2680,(R Z6197 u35 35),Z2680,Z2680⟩⟩,⟨⟨(R Z321 u8 8),Z3749,(R Z6980 u88 88),(R Z321 u8 8)⟩,⟨Z1114,Z4910,(R Z7474 u80 80),Z1114⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5555,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2841,(R Z6426 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u44 Z578 44),Z4088,(R Z7091 u52 52),(R u44 Z578 44)⟩,⟨Z1355,Z5065,(R (R Z7628 u52 52) u85 85),Z1355⟩,⟨(R u37 Z2291 37),Z5824,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6715 u4 4),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z726,Z4300,(R Z7216 u85 85),Z726⟩,⟨Z1511,Z5193,(R (R Z7795 u35 35) u128 128),Z1511⟩,⟨Z2433,(R Z6021 u4 4),Z2433,Z2433⟩,⟨(R Z3260 u128 128),(R (R Z6794 u4 4) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3550,(R Z6917 u80 80),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z979 91),Z4614,Z7385,(R u91 Z979 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5452,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u37 Z2716 37),Z6270,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R Z7023 u52 52),(R u65 Z434 65)⟩,⟨Z1158,Z4955,(R Z7498 u85 85),Z1158⟩,⟨(R u44 (R u34 Z2131 34) 44),Z5601,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z2874,(R Z6469 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z644,Z4128,(R (R Z7117 u88 88) u128 128),Z644⟩,⟨(R u91 Z1387 91),Z5091,(R (R Z7658 u35 35) u88 88),(R u91 Z1387 91)⟩,⟨Z2345,(R Z5938 u52 52),Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R Z6734 u4 4),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4364,Z7242,Z768⟩,⟨Z1531,Z5231,Z1531,Z1531⟩,⟨(R u57 Z2499 57),(R Z6056 u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3279,(R (R Z6816 u4 4) u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,(R (R Z6937 u35 35) u80 80),(R u65 Z129 65)⟩,⟨Z1035,Z4656,(R Z7406 u80 80),Z1035⟩,⟨(R u101 Z1893 101),Z5481,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2776 u38 38),(R Z6305 u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z486,Z3841,(R Z7040 u85 85),Z486⟩,⟨Z1206,Z4987,(R Z7553 u52 52),Z1206⟩,⟨(R Z2219 u108 108),Z5705,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),Z6513,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z678,Z4182,Z7164,Z678⟩,⟨(R u27 Z1404 27),Z5116,(R Z7699 u35 35),(R u27 Z1404 27)⟩,⟨Z2376,(R (R Z5972 u4 4) u80 80),Z2376,Z2376⟩,⟨Z3170,(R Z6753 u4 4),Z3170,Z3170⟩⟩,⟨⟨Z793,Z4416,(R Z7288 u52 52),Z793⟩,⟨Z1548,Z5305,Z1548,Z1548⟩,⟨Z2568,(R Z6117 u85 85),Z2568,Z2568⟩,⟨Z3375,(R (R Z6838 u4 4) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3641,(R Z6958 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1098,Z4712,(R (R (R Z7430 u52 52) u80 80) u88 88),Z1098⟩,⟨(R u101 Z1941 101),Z5510,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,(R Z6353 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z511,Z3880,Z7066,Z511⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5027,(R Z7582 u85 85),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2236 44),Z5748,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2952 57),(R (R Z6599 u35 35) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z703,Z4242,Z7185,Z703⟩,⟨Z1477,Z5159,(R (R Z7729 u52 52) u128 128),Z1477⟩,⟨Z2409,(R (R Z5995 u4 4) u35 35),Z2409,Z2409⟩,⟨Z3204,(R (R Z6775 u4 4) u52 52),Z3204,Z3204⟩⟩,⟨⟨Z883,Z4488,(R Z7316 u52 52),Z883⟩,⟨(R u91 Z1580 91),Z5337,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2621,Z6160,Z2621,Z2621⟩,⟨Z3437,(R (R Z6878 u4 4) u52 52),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3447,(R (R Z6883 u4 4) u128 128),(R u1 Z9 1)⟩,⟨Z904,Z4508,(R Z7326 u85 85),Z904⟩,⟨(R u91 Z1591 91),Z5352,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,(R Z6166 u128 128),Z2630,Z2630⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3668,(R Z6966 u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1103,Z4722,(R Z7439 u80 80),Z1103⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5525,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2827,Z6377,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z541 91),Z3886,(R Z7071 u80 80),(R u91 Z541 91)⟩,⟨Z1307,Z5038,(R (R Z7600 u35 35) u85 85),Z1307⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5789,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2974 121),Z6665,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z714,Z4254,(R (R Z7190 u80 80) u88 88),Z714⟩,⟨(R Z1498 u85 85),Z5174,(R (R Z7783 u35 35) u52 52),(R Z1498 u85 85)⟩,⟨Z2416,(R Z6009 u4 4),Z2416,Z2416⟩,⟨Z3209,(R (R (R Z6780 u4 4) u80 80) u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R Z6902 u80 80),(R u65 Z30 65)⟩,⟨Z935,Z4550,(R Z7349 u52 52),Z935⟩,⟨Z1628,Z5427,Z1628,Z1628⟩,⟨Z2691,Z6225,Z2691,Z2691⟩⟩,⟨⟨(R u72 Z335 72),Z3757,(R Z6988 u52 52),(R u72 Z335 72)⟩,⟨Z1141,Z4922,(R Z7480 u80 80),Z1141⟩,⟨(R u104 (R Z2058 u100 100) 104),Z5571,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨Z2852,(R Z6438 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R Z612 u80 80),Z4104,(R Z7101 u85 85),(R Z612 u80 80)⟩,⟨(R u27 Z1367 27),Z5072,(R (R Z7634 u35 35) u88 88),(R u27 Z1367 27)⟩,⟨(R u101 Z2310 101),Z5849,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6720 u4 4),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z737,Z4320,(R Z7224 u85 85),Z737⟩,⟨Z1518,Z5208,(R Z7837 u52 52),Z1518⟩,⟨Z2439,(R (R Z6027 u4 4) u128 128),Z2439,Z2439⟩,⟨Z3268,(R (R Z6802 u4 4) u52 52),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R Z6923 u35 35),(R u65 Z67 65)⟩,⟨Z990,Z4628,Z7390,Z990⟩,⟨(R Z1815 u100 100),Z5460,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u101 Z2734 101),Z6283,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3820,Z7029,Z459⟩,⟨Z1193,Z4964,(R (R Z7508 u52 52) u88 88),Z1193⟩,⟨(R (R Z2164 u98 98) u108 108),Z5647,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u104 Z2897 104),(R Z6482 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z666,Z4154,(R Z7127 u128 128),Z666⟩,⟨(R u91 Z1392 91),Z5099,(R (R Z7677 u88 88) u128 128),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),(R Z5958 u4 4),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),(R Z6742 u4 4),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4386,(R Z7260 u35 35),(R Z774 u80 80)⟩,⟨Z1537,Z5247,Z1537,Z1537⟩,⟨(R u121 Z2525 121),Z6093,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3284,(R (R Z6824 u4 4) u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z175,Z3603,(R Z6944 u80 80),Z175⟩,⟨(R Z1041 u88 88),Z4668,(R (R (R Z7414 u35 35) u80 80) u85 85),(R Z1041 u88 88)⟩,⟨(R u101 Z1898 101),Z5491,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2788,(R Z6327 u80 80),Z2788,Z2788⟩⟩,⟨⟨Z498,Z3861,(R Z7049 u52 52),Z498⟩,⟨Z1216,Z4997,(R (R Z7563 u52 52) u128 128),Z1216⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5724,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2940 121),(R Z6578 u35 35),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z683,Z4198,(R (R Z7169 u52 52) u128 128),Z683⟩,⟨(R u91 Z1426 91),Z5135,Z7718,(R u91 Z1426 91)⟩,⟨Z2381,(R (R Z5977 u4 4) u85 85),Z2381,Z2381⟩,⟨Z3178,(R Z6761 u4 4),Z3178,Z3178⟩⟩,⟨⟨(R Z801 u8 8),Z4436,(R Z7293 u80 80),(R Z801 u8 8)⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨Z2582,Z6125,Z2582,Z2582⟩,⟨Z3384,(R (R Z6854 u4 4) u35 35),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3463,Z6887,(R (R u1 Z18 1) u33 33)⟩,⟨Z911,Z4524,(R (R Z7331 u85 85) u128 128),Z911⟩,⟨(R u91 Z1598 91),Z5366,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,(R Z6173 u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u72 Z287 72),Z3729,(R (R Z6970 u85 85) u128 128),(R u72 Z287 72)⟩,⟨Z1107,Z4730,(R (R Z7443 u80 80) u128 128),Z1107⟩,⟨(R u101 Z1995 101),Z5533,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2831,(R Z6398 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z550 91),Z4054,(R (R Z7078 u52 52) u80 80),(R u91 Z550 91)⟩,⟨Z1331,Z5052,(R (R (R Z7604 u35 35) u85 85) u128 128),Z1331⟩,⟨Z2276,Z5805,Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z6681,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4270,(R (R Z7198 u52 52) u80 80),(R Z718 u80 80)⟩,⟨Z1502,Z5181,(R (R Z7787 u35 35) u52 52),Z1502⟩,⟨Z2421,(R (R Z6013 u4 4) u52 52),Z2421,Z2421⟩,⟨Z3233,(R (R Z6787 u4 4) u80 80),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R Z6908 u35 35),(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4596,(R Z7365 u35 35),(R u27 Z954 27)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5431,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2697 u100 100),Z6237,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3784,(R Z7003 u35 35),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4928,(R (R (R Z7485 u52 52) u80 80) u128 128),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5583,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2856,(R (R Z6445 u85 85) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4112,(R Z7107 u88 88),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1379 91),Z5079,(R Z7640 u88 88),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z5869,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6727 u4 4) u52 52),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z749,Z4342,(R (R Z7229 u35 35) u88 88),Z749⟩,⟨Z1524,Z5215,(R Z7842 u128 128),Z1524⟩,⟨(R u44 Z2447 44),(R Z6042 u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3272,(R (R (R Z6806 u4 4) u85 85) u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z6929,(R u1 Z100 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4640,(R (R Z7394 u52 52) u128 128),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u37 Z1881 37),Z5473,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2753,(R Z6295 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z478,Z3825,(R (R Z7033 u52 52) u128 128),Z478⟩,⟨(R (R Z1197 u85 85) u88 88),Z4970,(R Z7513 u35 35),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2168 u98 98),Z5659,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2925 57),(R Z6488 u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z671,Z4162,(R Z7142 u35 35),Z671⟩,⟨(R u27 Z1396 27),Z5104,(R (R Z7681 u88 88) u128 128),(R u27 Z1396 27)⟩,⟨Z2359,(R Z5965 u4 4),Z2359,Z2359⟩,⟨(R u121 Z3144 121),(R Z6746 u4 4),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z780,Z4400,(R Z7279 u52 52),Z780⟩,⟨Z1541,Z5261,Z1541,Z1541⟩,⟨Z2541,Z6101,Z2541,Z2541⟩,⟨Z3326,(R (R (R Z6828 u4 4) u88 88) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3615,Z6948,(R Z191 u100 100)⟩,⟨Z1065,Z4680,(R (R Z7420 u80 80) u85 85),Z1065⟩,⟨(R u101 Z1903 101),Z5497,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2794,(R Z6340 u80 80),Z2794,Z2794⟩⟩,⟨⟨Z502,Z3868,(R Z7053 u80 80),Z502⟩,⟨(R Z1224 u8 8),Z5005,(R (R Z7572 u85 85) u88 88),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),Z5732,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2944 121),(R (R Z6586 u35 35) u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z687,Z4218,(R Z7173 u80 80),Z687⟩,⟨(R u91 Z1430 91),Z5141,(R Z7722 u128 128),(R u91 Z1430 91)⟩,⟨Z2392,(R (R Z5983 u4 4) u88 88),Z2392,Z2392⟩,⟨Z3183,(R Z6765 u4 4),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z836 1),Z4456,(R (R Z7298 u35 35) u80 80),(R u1 Z836 1)⟩,⟨(R u27 Z1560 27),Z5325,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2590 u98 98),Z6145,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3390,(R Z6871 u4 4),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R Z6892 u35 35),(R u65 Z22 65)⟩,⟨Z922,Z4532,(R Z7338 u88 88),Z922⟩,⟨Z1618,Z5383,Z1618,Z1618⟩,⟨Z2675,(R Z6182 u85 85),Z2675,Z2675⟩⟩,⟨⟨Z300,Z3745,(R Z6977 u88 88),Z300⟩,⟨Z1111,Z4907,(R (R Z7458 u35 35) u80 80),Z1111⟩,⟨(R u101 Z1999 101),Z5538,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2837,(R (R Z6413 u35 35) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z558 91),Z4076,(R Z7082 u85 85),(R u91 Z558 91)⟩,⟨Z1351,Z5061,(R (R Z7623 u52 52) u85 85),Z1351⟩,⟨(R u37 Z2285 37),Z5813,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),(R Z6710 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4288,(R Z7211 u52 52),(R Z723 u80 80)⟩,⟨Z1507,Z5190,(R (R Z7792 u35 35) u52 52),Z1507⟩,⟨Z2430,(R Z6017 u4 4),Z2430,Z2430⟩,⟨Z3257,(R (R Z6791 u4 4) u80 80),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3538,Z6914,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z971 91),Z4608,(R (R Z7369 u35 35) u128 128),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5445,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2703 37),Z6249,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3792,(R Z7007 u35 35),(R u1 Z411 1)⟩,⟨Z1152,Z4943,(R (R Z7489 u85 85) u88 88),Z1152⟩,⟨(R u44 (R u34 Z2119 34) 44),Z5595,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2861,(R Z6452 u88 88),Z2861,Z2861⟩⟩,⟨⟨Z640,Z4120,(R (R Z7114 u52 52) u88 88),Z640⟩,⟨(R u91 Z1383 91),Z5088,(R (R Z7655 u35 35) u88 88),(R u91 Z1383 91)⟩,⟨Z2339,(R Z5894 u80 80),Z2339,Z2339⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6731 u4 4),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z764,Z4356,(R Z7235 u88 88),Z764⟩,⟨Z1528,Z5227,(R Z7848 u128 128),Z1528⟩,⟨(R u104 Z2463 104),(R Z6050 u85 85),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3276,(R (R Z6813 u4 4) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R (R Z6933 u80 80) u85 85),(R u65 Z125 65)⟩,⟨Z1029,Z4650,(R (R Z7398 u80 80) u85 85),Z1029⟩,⟨(R u101 Z1890 101),Z5478,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2764,(R (R Z6301 u80 80) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z483,Z3835,Z7037,Z483⟩,⟨Z1202,Z4980,(R (R Z7535 u35 35) u52 52),Z1202⟩,⟨Z2211,Z5680,Z2211,Z2211⟩,⟨(R u121 Z2932 121),(R (R Z6492 u88 88) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z675,Z4176,Z7161,Z675⟩,⟨(R u27 Z1400 27),Z5111,(R Z7685 u88 88),(R u27 Z1400 27)⟩,⟨Z2369,(R (R Z5969 u4 4) u80 80),Z2369,Z2369⟩,⟨Z3158,(R Z6750 u4 4),Z3158,Z3158⟩⟩,⟨⟨Z787,Z4410,Z7285,Z787⟩,⟨Z1545,Z5281,Z1545,Z1545⟩,⟨(R u34 Z2560 34),(R Z6110 u80 80),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3341,(R (R Z6835 u4 4) u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3635,(R Z6955 u52 52),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z4700,(R (R (R Z7425 u35 35) u80 80) u88 88),Z1095⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5507,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2802,(R (R Z6345 u80 80) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z508,Z3876,Z7062,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5022,(R (R Z7576 u85 85) u88 88),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2233 44),Z5745,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2949 57),(R Z6596 u35 35),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z691,Z4232,Z7182,Z691⟩,⟨Z1469,Z5146,(R Z7726 u128 128),Z1469⟩,⟨Z2405,(R Z5987 u4 4),Z2405,Z2405⟩,⟨Z3201,(R (R Z6770 u4 4) u35 35),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z866 65),Z4472,(R Z7305 u80 80),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),Z5329,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,(R Z6153 u52 52),Z2594,Z2594⟩,⟨Z3417,(R Z6875 u4 4),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z6898,(R u65 Z26 65)⟩,⟨Z931,Z4542,(R (R Z7342 u88 88) u128 128),Z931⟩,⟨Z1623,Z5420,Z1623,Z1623⟩,⟨Z2682,Z6209,Z2682,Z2682⟩⟩,⟨⟨(R Z322 u8 8),Z3750,(R (R Z6981 u88 88) u128 128),(R Z322 u8 8)⟩,⟨Z1115,Z4912,(R (R Z7475 u52 52) u80 80),Z1115⟩,⟨(R u104 (R u72 Z2047 72) 104),Z5557,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2843,(R Z6428 u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u44 Z584 44),Z4092,Z7093,(R u44 Z584 44)⟩,⟨Z1356,Z5066,(R (R (R Z7629 u52 52) u85 85) u128 128),Z1356⟩,⟨(R u37 Z2294 37),Z5832,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6716 u4 4) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z728,Z4304,(R (R Z7218 u35 35) u85 85),Z728⟩,⟨Z1512,Z5194,(R (R Z7796 u35 35) u128 128),Z1512⟩,⟨Z2434,(R Z6022 u4 4),Z2434,Z2434⟩,⟨(R Z3262 u128 128),(R Z6795 u4 4),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,Z6918,(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z4616,Z7386,(R u91 Z980 91)⟩,⟨Z1811,Z5453,Z1811,Z1811⟩,⟨(R u37 Z2719 37),Z6274,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,Z7024,(R u65 Z437 65)⟩,⟨Z1161,Z4957,(R Z7499 u85 85),Z1161⟩,⟨(R u44 (R u34 Z2132 34) 44),Z5605,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6472 u88 88),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z647,Z4134,Z7122,Z647⟩,⟨(R u91 Z1388 91),Z5093,(R (R (R Z7659 u35 35) u88 88) u128 128),(R u91 Z1388 91)⟩,⟨Z2348,Z5946,Z2348,Z2348⟩,⟨(R u57 Z3117 57),(R (R Z6735 u4 4) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z770,Z4372,Z7243,Z770⟩,⟨Z1533,Z5233,Z1533,Z1533⟩,⟨(R Z2511 u33 33),Z6082,(R Z2511 u33 33),(R Z2511 u33 33)⟩,⟨Z3280,(R (R (R Z6817 u4 4) u85 85) u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z6940 u80 80),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z4660,(R (R Z7407 u52 52) u80 80),(R Z1036 u88 88)⟩,⟨(R u101 Z1894 101),Z5482,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2777 u38 38),(R (R Z6313 u35 35) u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z488,Z3854,(R Z7041 u88 88),Z488⟩,⟨Z1208,Z4988,Z7555,Z1208⟩,⟨(R Z2220 u108 108),Z5718,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2936 121),(R Z6517 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z679,Z4184,Z7165,Z679⟩,⟨(R u91 Z1421 91),Z5127,(R Z7700 u35 35),(R u91 Z1421 91)⟩,⟨Z2377,(R Z5973 u4 4),Z2377,Z2377⟩,⟨Z3172,(R (R Z6755 u4 4) u35 35),Z3172,Z3172⟩⟩,⟨⟨Z796,Z4418,(R (R Z7289 u52 52) u128 128),Z796⟩,⟨Z1549,Z5307,Z1549,Z1549⟩,⟨Z2571,(R Z6118 u85 85),Z2571,Z2571⟩,⟨Z3376,(R (R Z6850 u4 4) u35 35),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3661,(R (R Z6959 u85 85) u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1099,Z4714,(R (R Z7431 u80 80) u88 88),Z1099⟩,⟨Z1958,Z5512,Z1958,Z1958⟩,⟨Z2806,(R Z6354 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z512,Z3881,(R Z7067 u128 128),Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5028,(R (R Z7584 u52 52) u85 85),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5749,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2953 57),(R (R Z6600 u35 35) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z704,Z4244,Z7186,Z704⟩,⟨Z1483,Z5161,Z7730,Z1483⟩,⟨Z2411,(R (R Z5996 u4 4) u35 35),Z2411,Z2411⟩,⟨(R Z3205 u128 128),(R Z6776 u4 4),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z894,Z4492,Z7317,Z894⟩,⟨(R u91 Z1584 91),Z5338,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2623,Z6161,Z2623,Z2623⟩,⟨Z3441,(R (R Z6879 u4 4) u52 52),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38174 ok38174)
