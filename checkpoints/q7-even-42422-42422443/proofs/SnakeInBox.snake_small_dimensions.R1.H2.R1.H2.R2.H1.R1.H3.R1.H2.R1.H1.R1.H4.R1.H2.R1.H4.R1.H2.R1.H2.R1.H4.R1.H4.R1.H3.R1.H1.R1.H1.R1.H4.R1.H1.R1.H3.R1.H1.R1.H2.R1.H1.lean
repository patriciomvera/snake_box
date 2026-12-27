import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020102025499227619436) (lf 693635711173345300) (lf 57349)) (node (lf 86441664369572614550798358) (lf 107212853870620) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466967) (lf 1144024266716463128) (lf 466967) (lf 466967)) (node (lf 1827035) (lf 107764152664132) (lf 1827035) (lf 1827035))) (node (node (lf 110511187435657) (lf 141303956250849) (lf 96767358402586) (lf 110511187435657)) (node (lf 11208532131) (lf 1144021518340046878) (lf 11208532131) (lf 11208532131)) (node (lf 12953428125) (lf 1080969475228434476) (lf 12953428125) (lf 12953428125)) (node (lf 1843361) (lf 76974940848136) (lf 1843361) (lf 1843361))) (node (node (lf 7748434236364146507923) (lf 3375401) (lf 8707655926492527198244) (lf 7748434236364146507923)) (node (lf 97318121824421) (lf 1008913531800387648) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463387459588) (lf 135798813491208) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68726792478765) (lf 8707863076682223829000) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805780617) (lf 3539285) (lf 130849266335814) (lf 10805780617)) (node (lf 131403519221903) (lf 963857191340261406) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 738675004706947098) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 8781650055176219508748) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597603) (lf 2105597) (lf 8707601874500905631764) (lf 1597603)) (node (lf 7010483411371519295630) (lf 16107307075) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2023591) (lf 1080989265364287516) (lf 2023591) (lf 2023591)) (node (lf 16980222109) (lf 135804584968262) (lf 16980222109) (lf 16980222109))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 1062934181703188506) (lf 9887652997285959254020)) (node (lf 88255274414894044227608610) (lf 878297596391964716) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 9371972905825460846638) (lf 4362592287) (lf 4362592287)) (node (lf 55531981545509) (lf 8191020976244990836744) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 117110136283269) (lf 3424565) (lf 1071946878650286116) (lf 117110136283269)) (node (lf 12550774947) (lf 963886881576763476) (lf 12550774947) (lf 12550774947)) (node (lf 13490487432) (lf 806234502648332300) (lf 13490487432) (lf 13490487432)) (node (lf 9298240007368016167084) (lf 7231790286609372577804) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 120409073901723) (lf 3514795) (lf 15838576720) (lf 120409073901723)) (node (lf 1369129474381430824) (lf 1008911879311720512) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1745093) (lf 1112518860668239898) (lf 1745093) (lf 1745093)) (node (lf 7852564565) (lf 6493947546356924235790) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13221568645) (lf 140203773386943) (lf 9932685332) (lf 13221568645)) (node (lf 53330676293657) (lf 1026927927625547800) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416622745) (lf 1080981568916996126) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 974928) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 113811198713999) (lf 3293455) (lf 8707601881097975398432) (lf 113811198713999)) (node (lf 8412490009117514285188) (lf 878307492130979886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1117015866312949856) (lf 17114325167) (lf 17114325167)) (node (lf 1062975421309026468) (lf 6493992579054663139336) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14429659287) (lf 3350935) (lf 999895880608301104) (lf 14429659287)) (node (lf 1417381) (lf 131956428505099) (lf 1417381) (lf 1417381)) (node (lf 1925339) (lf 1071955127001006092) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 8191075021639542636556) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (node (lf 132503030800529) (lf 136355549151352) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108007568553951382) (lf 1112485875990003748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 7231916388498450808846) (lf 974951) (lf 974951)))) (node (node (node (lf 10134560903) (lf 70926620958785) (lf 6051252716781923729434) (lf 10134560903)) (node (lf 123705863938201) (lf 1116999920441557020) (lf 123705863938201) (lf 123705863938201)) (node (lf 16845856923) (lf 1008916278968844328) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 15838666860) (lf 1843297) (lf 1843297))) (node (node (lf 97317584773257) (lf 3244315) (lf 1071944679626948640) (lf 97317584773257)) (node (lf 11745419399) (lf 131954483036212) (lf 11745419399) (lf 11745419399)) (node (lf 12953526433) (lf 9372063005305799114848) (lf 12953526433) (lf 12953526433)) (node (lf 7315742819) (lf 8191237149027105013768) (lf 7315742819) (lf 7315742819))) (node (node (lf 10330428900450345598996) (lf 3227975) (lf 13153992772) (lf 10330428900450345598996)) (node (lf 1433647) (lf 138554572824700) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 882803943187972116) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 8707745985290935238668) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1286285) (lf 3473785) (lf 1286285) (lf 1286285)) (node (lf 1466515) (lf 9371702677753190219800) (lf 1466515) (lf 1466515)) (node (lf 16711950537) (lf 1153019921904435236) (lf 16711950537) (lf 16711950537)) (node (lf 8523849851) (lf 1152999578522927118) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 286727) (lf 1711438235534524524) (lf 6051252713483388846100) (lf 286727)) (node (lf 105014166282395) (lf 107214061830190) (lf 105014166282395) (lf 105014166282395)) (node (lf 1515699) (lf 7084306414808068325404) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 13153894451) (lf 14967070931) (lf 14967070931))) (node (node (lf 7379382255801213173892) (lf 9482770506747171700928) (lf 8191237158922709663770) (lf 7379382255801213173892)) (node (lf 1859747) (lf 878304193193394216) (lf 1859747) (lf 1859747)) (node (lf 16980025517) (lf 1117002670294368300) (lf 16980025517) (lf 16980025517)) (node (lf 7181475939) (lf 5682236760618164142088) (lf 7181475939) (lf 7181475939))) (node (node (lf 46731190509587) (lf 3506473) (lf 107763145932836) (lf 46731190509587)) (node (lf 97318121808009) (lf 1116999922857476160) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 16577003528) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399517228) (lf 140746616209416) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1269787) (lf 3473751) (lf 1071978764487606342) (lf 1269787)) (node (lf 16040583343) (lf 1144001176435408926) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1112485875318915098) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 140746884644876) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1409359877) (lf 2072813) (lf 792714903646765076) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 139651064135806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362543157) (lf 6346436652957855711262) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266031079580) (lf 2023494) (lf 1135030266031079580) (lf 1135030266031079580))) (node (node (lf 918828891648401540) (lf 3227913) (lf 8707863086577828479002) (lf 918828891648401540)) (node (lf 88255274414894044227608580) (lf 109964250415148) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 1080989266974900276) (lf 8523341883) (lf 8523341883)) (node (lf 64328208785445) (lf 9445399573259522048008) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7822230218758660702340) (lf 3359031) (lf 8781650068370359042084) (lf 7822230218758660702340)) (node (lf 128655344107682) (lf 131955624009812) (lf 128655344107682) (lf 128655344107682)) (node (lf 745539) (lf 882782500765073420) (lf 745539) (lf 745539)) (node (lf 9298240007367613317292) (lf 81373255860236) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 981886983818403986) (lf 3457381) (lf 1153051255569743952) (lf 981886983818403986)) (node (lf 106114751783081) (lf 125357748519012) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295802005) (lf 87966299349024) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 8707556835206096961550) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074183301) (lf 9445881518900173848766) (lf 999880487445594132) (lf 11074183301)) (node (lf 10625756967207516209176) (lf 1135014318682636312) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16711688377) (lf 7084333443002902364200) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 129750358917200) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 927837190414786694) (lf 3178773) (lf 96767761055776) (lf 927837190414786694)) (node (lf 1368103) (lf 1026927929101942830) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 1117018065336205412) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 14429708439) (lf 3473729) (lf 1062946276331094064) (lf 14429708439)) (node (lf 1941677) (lf 1135030264486920288) (lf 1941677) (lf 1941677)) (node (lf 13758931085) (lf 806234502782550030) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762366017742) (lf 738667309400621068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (node (lf 8855234388183685070992) (lf 1144052853481914492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101255881) (lf 135800692457508) (lf 15101255881) (lf 15101255881)) (node (lf 2023655) (lf 96766553096206) (lf 2023655) (lf 2023655)))) (node (node (node (lf 747680011046158471) (lf 141304359002353) (lf 7231862351899992031258) (lf 747680011046158471)) (node (lf 106113677861009) (lf 878296495940796446) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953542829) (lf 1080980470076440616) (lf 12953542829) (lf 12953542829)) (node (lf 70925010214945) (lf 15972884590) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 792721505079378056) (lf 3490077) (lf 1071944679627030560) (lf 792721505079378056)) (node (lf 26940786663461) (lf 878307492936286266) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115288670369) (lf 806221308240166920) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040960235) (lf 74772159971336) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954929301) (lf 3260747) (lf 122058944790596) (lf 88520954929301)) (node (lf 61026184060943) (lf 1144052856904466556) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972559) (lf 81369229582356) (lf 14966972559) (lf 14966972559)) (node (lf 1007733) (lf 999876089399001100) (lf 1007733) (lf 1007733))) (node (node (lf 52229017165851) (lf 3219847) (lf 52229017165851) (lf 52229017165851)) (node (lf 11363716797751741530132) (lf 7895990173451506008088) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117015867253227720) (lf 1112496871911751728) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523833435) (lf 1152999578523009038) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 1204357) (lf 16980599021) (lf 8707583860102396117012) (lf 1204357)) (node (lf 105014166282383) (lf 13422952459) (lf 105014166282383) (lf 105014166282383)) (node (lf 2023609) (lf 7084333436405832597532) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 1062957276212330564) (lf 16846119067) (lf 16846119067))) (node (node (lf 7379454317793767399556) (lf 9482761497348356702400) (lf 9445615755937240875034) (lf 7379454317793767399556)) (node (lf 55528357404707) (lf 963877533915988008) (lf 55528357404707) (lf 55528357404707)) (node (lf 1135012671697354924) (lf 1144046258291195948) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15504023779) (lf 639585919246123016) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801187861) (lf 3440943) (lf 999889283538534436) (lf 46732801187861)) (node (lf 828759099802173604) (lf 117661167542358) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8412670172895966150788) (lf 1112519958971924488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091627) (lf 7231763265011608305676) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85231410240267290920763402) (lf 3162463) (lf 17180917830) (lf 85231410240267290920763402)) (node (lf 8781505959783715618958) (lf 131952670801960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531287650685304852) (lf 135800021368858) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007157) (lf 6051198666989325418510) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 115457138711704186634747966) (lf 882786895523250196) (lf 2483134469)) (node (lf 35736342749213) (lf 878296495538143256) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362543145) (lf 8412471989217083588638) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034775) (lf 130849870561350) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9961448981879698046982) (lf 3244301) (lf 140747824168986) (lf 9961448981879698046982)) (node (lf 125905692598437) (lf 1035935128222482476) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 1026930679088971840) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 84671522357256) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1677910035) (lf 3506487) (lf 8781713118765142343716) (lf 1677910035)) (node (lf 59926672416805) (lf 1008923977362178134) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679555) (lf 135799081926668) (lf 1679555) (lf 1679555)) (node (lf 69826438291503) (lf 693631313126834188) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143888236557) (lf 3457383) (lf 140752387571806) (lf 18143888236557)) (node (lf 132504104607919) (lf 139651399680126) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416725) (lf 1112511164489383968) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 87970459942926) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1105927) (lf 70927023841377) (lf 1153002877057892372) (lf 1105927)) (node (lf 123705863954589) (lf 878300893853155356) (lf 123705863954589) (lf 123705863954589)) (node (lf 1531963) (lf 900818892795314216) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 140749501890640) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 88520417992845) (lf 3375385) (lf 8191237162221244547104) (lf 88520417992845)) (node (lf 6912532515) (lf 1135014320159031342) (lf 6912532515) (lf 6912532515)) (node (lf 11806492703664705568816) (lf 139654084493438) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13208400238163494748198) (lf 7231916385199915925512) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 18143619768341) (lf 3178821) (lf 130853695766576) (lf 18143619768341)) (node (lf 130304007577765) (lf 1117018065000661092) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 98415820800014) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 9445471633052583362572) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (node (lf 1466419) (lf 6420223625954293252120) (lf 1466419) (lf 1466419)) (node (lf 14430052505) (lf 135800692539428) (lf 14430052505) (lf 14430052505)) (node (lf 13872528070710259515448) (lf 882783597659455502) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1188972292462395396) (lf 141304358969537) (lf 90170288537626) (lf 1188972292462395396)) (node (lf 8264866511433774596240) (lf 963877533244899358) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12550840477) (lf 9150593959243499175976) (lf 12550840477) (lf 12550840477)) (node (lf 12987084341976450596896) (lf 17181892736) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5570207763) (lf 3178785) (lf 129753110380576) (lf 5570207763)) (node (lf 26940786647049) (lf 1026927929907249210) (lf 26940786647049) (lf 26940786647049)) (node (lf 1597507) (lf 1112470480947937288) (lf 1597507) (lf 1597507)) (node (lf 16040943843) (lf 1071931485487415304) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805780631) (lf 3244369) (lf 129755526299716) (lf 10805780631)) (node (lf 11142328850567662002214) (lf 711654512695427100) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580942) (lf 999897533499818004) (lf 184724396580942) (lf 184724396580942)) (node (lf 811091) (lf 1152998479011299340) (lf 811091) (lf 811091))) (node (node (lf 52229017165839) (lf 3441021) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622741) (lf 7084360455804573614104) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867118911640) (lf 11811577904) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980599003) (lf 9445732842930482954254) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1335431) (lf 17249050869) (lf 738671707447132180) (lf 1335431)) (node (lf 105014032031887) (lf 123158389719136) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564839) (lf 1080969474154692636) (lf 1564839) (lf 1564839)) (node (lf 15101239453) (lf 12013142086) (lf 15101239453) (lf 15101239453))) (node (node (lf 1155085) (lf 3252619) (lf 1071941381092065306) (lf 1155085)) (node (lf 55528894308389) (lf 131954482937896) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135012671294636188) (lf 8412580084404233699374) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 8634112179769926238370) (lf 6493920521460625080328) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 83418980840616371454885892) (lf 3211569) (lf 1153011673150832676) (lf 83418980840616371454885892)) (node (lf 828759099802157192) (lf 16107765955) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12027736546106338197510) (lf 806225706555179020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091565) (lf 8781289767206029213708) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85232590957989897410068490) (lf 3375457) (lf 14898937936) (lf 85232590957989897410068490)) (node (lf 35737416622121) (lf 109963243552820) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 10335182874) (lf 14295916693) (lf 14295916693)) (node (lf 8121131061) (lf 81373390077966) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 4630814725) (lf 141304358985951) (lf 8781532965983954173972) (lf 4630814725)) (node (lf 53330676293663) (lf 878307490654584856) (lf 53330676293663) (lf 53330676293663)) (node (lf 8120639529) (lf 8412490003615593103390) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 122053777408080) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 81605370723245044522893318) (lf 3162383) (lf 7231862355198526914592) (lf 81605370723245044522893318)) (node (lf 125905692565637) (lf 1116999921515298860) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819325103) (lf 9371954901322555981888) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 7231844327605877866504) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5838725143) (lf 3440955) (lf 107763951239216) (lf 5838725143)) (node (lf 11879686309) (lf 1135024766928781398) (lf 11879686309) (lf 11879686309)) (node (lf 1794255) (lf 9396215820) (lf 1794255) (lf 1794255)) (node (lf 140203907735787) (lf 9445426597056309575692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1279039888305635340) (lf 3195245) (lf 140753461313646) (lf 1279039888305635340)) (node (lf 132504104607917) (lf 131956428898400) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 16577200160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 738668409583337486) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764803079) (lf 70927023611969) (lf 130851816718356) (lf 4764803079)) (node (lf 106113677910161) (lf 1008913529384468508) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564859) (lf 8265006128515753967656) (lf 1564859) (lf 1564859)) (node (lf 9371954918371161194654) (lf 16577708126) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 97317584773263) (lf 3490073) (lf 9445615759235775758368) (lf 97317584773263)) (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 11806492703664302850080) (lf 1080989269256601686) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 135255904018598) (lf 8707655911099364409352) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 31338296188949) (lf 3293509) (lf 13153910852) (lf 31338296188949)) (node (lf 11611185293) (lf 1117019164512288870) (lf 11611185293) (lf 11611185293)) (node (lf 5436465167) (lf 1062927584633184270) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363505) (lf 882782497476739084) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1319069) (lf 3375481) (lf 1319069) (lf 1319069)) (node (lf 417811) (lf 8412471985918548705304) (lf 417811) (lf 417811)) (node (lf 15101239449) (lf 11006828580) (lf 15101239449) (lf 15101239449)) (node (lf 16712114361) (lf 9445615749340171108366) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 84122371432581) (lf 141304224751857) (lf 7231916395095520575514) (lf 84122371432581)) (node (lf 8265006124671490523280) (lf 131951998779403) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16980074653) (lf 1144046258022760488) (lf 16980074653) (lf 16980074653)) (node (lf 17248821471) (lf 5239505895649074839560) (lf 17248821471) (lf 17248821471))) (node (node (lf 14161191059) (lf 3522851) (lf 792723699068698660) (lf 14161191059)) (node (lf 10920688686960707141640) (lf 1144021520219095098) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1728707) (lf 135798813409288) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 1062924286098538504) (lf 2056427) (lf 2056427))) (node (node (lf 10805780629) (lf 3391829) (lf 9445804930211334963268) (lf 10805780629)) (node (lf 11879702671) (lf 774706006990356510) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 1112518860265586708) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1071933684510752780) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915343) (lf 3408255) (lf 52228882915343) (lf 52228882915343)) (node (lf 16443154581) (lf 8412580072309605793816) (lf 16443154581) (lf 16443154581)) (node (lf 6376087579) (lf 107764152582212) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 9445795893325266255886) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 155653) (lf 1711438235534573684) (lf 693635711844433940) (lf 155653)) (node (lf 86441664369572614550765582) (lf 107212988088350) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516135) (lf 1080989265095852056) (lf 516135) (lf 516135)) (node (lf 1794259) (lf 107760126132292) (lf 1794259) (lf 1794259))) (node (node (lf 110512261177481) (lf 141303956250817) (lf 8707655920994969059354) (lf 110512261177481)) (node (lf 1351843) (lf 878296496611885096) (lf 1351843) (lf 1351843)) (node (lf 16980123821) (lf 1026930677746794540) (lf 16980123821) (lf 16980123821)) (node (lf 17248821409) (lf 8781280757807751200776) (lf 17248821409) (lf 17248821409))) (node (node (lf 1220629) (lf 3408169) (lf 8781442902787499622436) (lf 1220629)) (node (lf 92919941079177) (lf 1026927930309902400) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459221259480481796) (lf 999897532694511624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68726792429613) (lf 9445732839631948070920) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12416458905) (lf 3359063) (lf 140746078945350) (lf 12416458905)) (node (lf 11745419407) (lf 1008893187614048286) (lf 11745419407) (lf 11745419407)) (node (lf 14430150867) (lf 806234503587856410) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 9445732841830971326476) (lf 2023603) (lf 2023603)))) (node (node (node (lf 873787397950718084) (lf 16980549869) (lf 8781388850795878055956) (lf 873787397950718084)) (node (lf 8191075032088930599054) (lf 16107724944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2023575) (lf 1117024659453181980) (lf 2023575) (lf 2023575)) (node (lf 1135030266031145164) (lf 573491) (lf 1135030266031145164) (lf 1135030266031145164))) (node (node (lf 95117487743109) (lf 3383707) (lf 1071941381092147226) (lf 95117487743109)) (node (lf 88255274378863047984037892) (lf 878300894926897196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 9371810779537410097204) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 81372987424776) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 6641530511650192507012) (lf 3473717) (lf 1153011673150914596) (lf 6641530511650192507012)) (node (lf 102266259734690) (lf 1008922877850550356) (lf 102266259734690) (lf 102266259734690)) (node (lf 745551) (lf 1112479277309526028) (lf 745551) (lf 745551)) (node (lf 8855504637150434525356) (lf 666609715362562060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 837756402579759250) (lf 3539297) (lf 15972810832) (lf 837756402579759250)) (node (lf 1369129474381414440) (lf 131954281414720) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2007253) (lf 1071955127940530202) (lf 2007253) (lf 2007253)) (node (lf 7852564533) (lf 7231817309306648477710) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000375941) (lf 9445881521099734106334) (lf 1062930883168223252) (lf 10000375941)) (node (lf 10625612834976808796184) (lf 1035935126880305176) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16711622837) (lf 1080987066475216926) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 2023504) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 113811198828687) (lf 3326223) (lf 7231916398394055458848) (lf 113811198828687)) (node (lf 8412526037914533249156) (lf 109964250431534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 1135030264822464608) (lf 17114325151) (lf 17114325151)) (node (lf 1099004218327990436) (lf 738665110377365512) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10671546515) (lf 3375425) (lf 11811733552) (lf 10671546515)) (node (lf 11611185293) (lf 131956428505155) (lf 11611185293) (lf 11611185293)) (node (lf 1053962173398220994) (lf 1153019920293822476) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507191861423) (lf 87970325725196) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 132504104607889) (lf 138554572406908) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150857) (lf 882803944261713956) (lf 14430150857) (lf 14430150857)) (node (lf 974935) (lf 792711604440793102) (lf 974935) (lf 974935)))) (node (node (node (lf 11208302727) (lf 14167680482238421270592) (lf 6493974574551758274586) (lf 11208302727)) (node (lf 106113677893777) (lf 1135014318951071772) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325083) (lf 1026930677478359080) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329681) (lf 16577822828) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 720655664502898824) (lf 3277083) (lf 999887084515360800) (lf 720655664502898824)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 12953460897) (lf 9372081019704308629600) (lf 12953460897) (lf 12953460897)) (node (lf 8255283307) (lf 107761266884616) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330428896601853558792) (lf 3342663) (lf 1062957271447371844) (lf 10330428896601853558792)) (node (lf 26941189316623) (lf 139654084452478) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 1112496870032703508) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011731837104) (lf 8781532961585907662860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (node (lf 1482805) (lf 1080958478769815576) (lf 1482805) (lf 1482805)) (node (lf 15101141145) (lf 1153057305299779620) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 999877188910710798) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 286739) (lf 141304224768237) (lf 7231844334202947633172) (lf 286739)) (node (lf 122606352326811) (lf 107214464483380) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564857) (lf 900812294920142876) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 13154803780) (lf 16846151899) (lf 16846151899))) (node (node (lf 7379454313395251101828) (lf 9482770506747171569856) (lf 107762474844186) (lf 7379454313395251101828)) (node (lf 1351717) (lf 878307491728326696) (lf 1351717) (lf 1351717)) (node (lf 16980025501) (lf 1144024268058640428) (lf 16980025501) (lf 16980025501)) (node (lf 6778806307) (lf 6051171642093026263048) (lf 6778806307) (lf 6778806307))) (node (node (lf 29139004497941) (lf 3391789) (lf 8707745998485074772004) (lf 29139004497941)) (node (lf 101716168319113) (lf 1135014321366990912) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 1062947927477813256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429788191944845590572) (lf 8781713103371979554824) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 17044376608787) (lf 3490135) (lf 1153043558988234822) (lf 17044376608787)) (node (lf 16040452239) (lf 774711504548495400) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 882803943590625306) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 8781713105571002810380) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 8191147083631627206676) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 878287699444989976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3825639465) (lf 7084306415907579953182) (lf 3825639465) (lf 3825639465)) (node (lf 1135026967093543068) (lf 129754385449030) (lf 1135026967093543068) (lf 1135026967093543068))) (node (node (lf 918828892453732493) (lf 3326217) (lf 8781650062872800903194) (lf 918828892453732493)) (node (lf 99517145063587) (lf 954870334929666092) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 1135039059573309492) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382426148) (lf 6051225685288554807304) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7822230220957683957892) (lf 3408183) (lf 129753378816036) (lf 7822230220957683957892)) (node (lf 128655344124066) (lf 1117009268907638868) (lf 128655344124066) (lf 128655344124066)) (node (lf 876635) (lf 98415686500364) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 9445399575458545303564) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952621714) (lf 3539301) (lf 1153052355081388112) (lf 981886983952621714)) (node (lf 97318524493969) (lf 126457260146790) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443416725) (lf 98417028759584) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 6051252710184853962766) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221666949) (lf 9408965512754617893054) (lf 9932767252) (lf 13221666949)) (node (lf 88521357631641) (lf 1144021517937393688) (lf 88521357631641) (lf 88521357631641)) (node (lf 12416524441) (lf 900815594260381736) (lf 12416524441) (lf 12416524441)) (node (lf 123710025097375) (lf 135805524607056) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 927837191354318991) (lf 3195157) (lf 8781442900588476366880) (lf 927837191354318991)) (node (lf 2751782947) (lf 1035935128356700206) (lf 2751782947) (lf 2751782947)) (node (lf 70922862534705) (lf 1144039663100477540) (lf 70922862534705) (lf 70922862534705)) (node (lf 61029808365639) (lf 8707601867903835865096) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14429642887) (lf 3506497) (lf 1071953475720052784) (lf 14429642887)) (node (lf 15906218125) (lf 1144037463741677664) (lf 15906218125) (lf 15906218125)) (node (lf 1941709) (lf 1112479277443743758) (lf 1941709) (lf 1941709)) (node (lf 9372026984762366017710) (lf 738667310071709708) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537361549) (lf 3359091) (lf 10537361549) (lf 10537361549)) (node (lf 8855301943827497320592) (lf 1080949682676662296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950551) (lf 90165322604580) (lf 16711950551) (lf 16711950551)) (node (lf 2023639) (lf 8707655914397899292686) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1122313) (lf 141304359002337) (lf 738675005982015514) (lf 1122313)) (node (lf 123708011454617) (lf 878307491057238046) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953542813) (lf 1080981569588084776) (lf 12953542813) (lf 12953542813)) (node (lf 1585337444088922192) (lf 16577839214) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 792721505079361672) (lf 3522845) (lf 1153009474127659040) (lf 792721505079361672)) (node (lf 22542605918217) (lf 109964250529850) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695649) (lf 1112466082901360648) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726115) (lf 999873890375745544) (lf 15906726115) (lf 15906726115))) (node (node (lf 84122774184073) (lf 3342667) (lf 8707863109667572662340) (lf 84122774184073)) (node (lf 61026049777679) (lf 711652313672171544) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714383) (lf 98416223453204) (lf 16040714383) (lf 16040714383)) (node (lf 958547) (lf 9395814412) (lf 958547) (lf 958547))) (node (node (lf 18144022421519) (lf 3375485) (lf 18144022421519) (lf 18144022421519)) (node (lf 93091568007182266614972436) (lf 8264925054926368129048) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008923978503880856) (lf 96762392371248) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523833403) (lf 122055320911886) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335429) (lf 16980599021) (lf 9445453623052120358932) (lf 1335429)) (node (lf 122606352326799) (lf 13423370384) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564851) (lf 7895990175650529263644) (lf 1564851) (lf 1564851)) (node (lf 14698586269) (lf 1071964475467087940) (lf 14698586269) (lf 14698586269))) (node (node (lf 106507) (lf 3162371) (lf 84667764621338) (lf 106507)) (node (lf 55528894275619) (lf 1008913530189774888) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135012671697354908) (lf 7084360467899201519662) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15772459235) (lf 78074452492296) (lf 15772459235) (lf 15772459235))) (node (node (lf 83417800140907063963435012) (lf 3457327) (lf 11006427172) (lf 83417800140907063963435012)) (node (lf 792726454291169416) (lf 123158725681248) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 56630687948871) (lf 1153019920025387016) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127639781) (lf 639588118269378572) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85232590831888008332066826) (lf 3211615) (lf 1071986461069115462) (lf 85232590831888008332066826)) (node (lf 1450033) (lf 131952939237420) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 98416626106394) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 6493920524759159963662) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 4630618117) (lf 115457138711704186634616894) (lf 882786896194338836) (lf 4630618117)) (node (lf 53328528793629) (lf 878297595049787416) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362543129) (lf 1080956280149180446) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034719) (lf 140749501890630) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 9961593097067773902854) (lf 3260685) (lf 8781713113267584204826) (lf 9961593097067773902854)) (node (lf 99517145063557) (lf 131952938418187) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 1117002671636545600) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 8707556831907562078216) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2080579607) (lf 3522871) (lf 882802288686039088) (lf 2080579607)) (node (lf 59926672416781) (lf 1035945575126450262) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 999897532962947084) (lf 1794253) (lf 1794253)) (node (lf 13503584176538450182222) (lf 693631313797922828) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 15944730714125) (lf 3506535) (lf 9445804944504986124382) (lf 15944730714125)) (node (lf 132503030849681) (lf 131955623592020) (lf 132503030849681) (lf 132503030849681)) (node (lf 134704470204565) (lf 10737836064) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 6493992582353198022670) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1006706695) (lf 70927023841345) (lf 122055723565076) (lf 1006706695)) (node (lf 88521357598865) (lf 878307490923020316) (lf 88521357598865) (lf 88521357598865)) (node (lf 1414164371814629402) (lf 1080966176425066536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699514015) (lf 140754065293392) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 97316511015053) (lf 3408153) (lf 107762877497376) (lf 97316511015053)) (node (lf 6912598055) (lf 1144021519413788718) (lf 6912598055) (lf 6912598055)) (node (lf 11806492703664705568800) (lf 1144050658216755320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 135255904018658) (lf 792708306576998408) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 13745439023113) (lf 3195205) (lf 140749300564016) (lf 13745439023113)) (node (lf 11879686285) (lf 1135032463510175844) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 9529876494) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 7231916387398939181068) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (node (lf 434227) (lf 7084306412609045069848) (lf 434227) (lf 434227)) (node (lf 16711868569) (lf 999889283538378788) (lf 16711868569) (lf 16711868569)) (node (lf 1693419988264583224) (lf 8191237152325639897102) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1188972293469052934) (lf 141304358904033) (lf 8707601877799440515098) (lf 1188972293469052934)) (node (lf 8265006124671624773784) (lf 1008913529518686238) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16980074677) (lf 1080989266169593896) (lf 16980074677) (lf 16980074677)) (node (lf 1843423) (lf 1071986465699643500) (lf 1843423) (lf 1843423))) (node (node (lf 82814444134824463330082835) (lf 3277089) (lf 130852622024736) (lf 82814444134824463330082835)) (node (lf 31338833158153) (lf 131954483085370) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 806234502379896840) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 1152996279988043784) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893321) (lf 3293521) (lf 130855037943876) (lf 10268893321)) (node (lf 91277957943850287122137102) (lf 109961632940060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 22549241934) (lf 12013699092) (lf 22549241934) (lf 22549241934)) (node (lf 111830139851395718072385586) (lf 999876089399083020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030448159) (lf 3539325) (lf 52231030448159) (lf 52231030448159)) (node (lf 101716973625493) (lf 9150395792063801491480) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 12013928496) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 129751902421006) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597575) (lf 17249050869) (lf 738671708118220820) (lf 1597575)) (node (lf 122606218076303) (lf 125357412974692) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564823) (lf 1144024266984898588) (lf 1564823) (lf 1564823)) (node (lf 16980385949) (lf 7986610246) (lf 16980385949) (lf 16980385949))) (node (node (lf 1206980094170578948) (lf 3326211) (lf 1153006175592693786) (lf 1206980094170578948)) (node (lf 55528088969221) (lf 1116999921246863400) (lf 55528088969221) (lf 55528088969221)) (node (lf 1564735) (lf 9298023799943902789678) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237060) (lf 3309873) (lf 999889283538616356) (lf 83418980840616371656237060)) (node (lf 11745468579) (lf 136352865214584) (lf 11745468579) (lf 11745468579)) (node (lf 12027736550504384708614) (lf 1112470481216372748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057627309) (lf 9445372553860781031436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87421711769747) (lf 3408225) (lf 1062971565098647632) (lf 87421711769747)) (node (lf 35737416605737) (lf 1116991673299042356) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916741) (lf 12013748250) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 8707529813608332689422) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 9463472261) (lf 141304358887647) (lf 9445615752638705991700) (lf 9463472261)) (node (lf 35736342732825) (lf 109964250251288) (lf 35736342732825) (lf 35736342732825)) (node (lf 8120639513) (lf 1080958479172468766) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 135804584968272) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 87420906365063) (lf 3211535) (lf 738678305187987488) (lf 87420906365063)) (node (lf 125906229436549) (lf 1135014320024813612) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 9371972915721065496640) (lf 12819325087) (lf 12819325087)) (node (lf 134705543946405) (lf 720650712538939400) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10268893331) (lf 3473723) (lf 8707746005082144538672) (lf 10268893331)) (node (lf 1450157) (lf 1144031966183538774) (lf 1450157) (lf 1450157)) (node (lf 1925327) (lf 16577036300) (lf 1925327) (lf 1925327)) (node (lf 140203907735783) (lf 6051252709085342334988) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1279039888305586188) (lf 3244397) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 132503030833297) (lf 1144037460319125600) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248573974) (lf 1062947929088426016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040562678857908) (lf 8191093037137563779086) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1543626759) (lf 70926889590881) (lf 140747421515796) (lf 1543626759)) (node (lf 123705863954577) (lf 1026927927893983260) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325083) (lf 1080969474959999016) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161129118) (lf 1071978764487606323) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 88520417976457) (lf 3522841) (lf 87966299504672) (lf 88520417976457)) (node (lf 15503532199) (lf 1008913530995081268) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 9150621006130030886998) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 8781442887394336833544) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 31337759285257) (lf 3342661) (lf 1071964470836248644) (lf 31337759285257)) (node (lf 15906218149) (lf 1135033563021803622) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 1062927585371848718) (lf 6375989319) (lf 6375989319)) (node (lf 141303419347121) (lf 882782498147827724) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10537312397) (lf 3408249) (lf 10537312397) (lf 10537312397)) (node (lf 1482931) (lf 1080956279746527256) (lf 1482931) (lf 1482931)) (node (lf 16711852233) (lf 16577232932) (lf 16711852233) (lf 16711852233)) (node (lf 17249018041) (lf 78070694854670) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 92918464454789) (lf 141304224751809) (lf 792718201510559770) (lf 92918464454789)) (node (lf 1335331) (lf 131954482855966) (lf 1335331) (lf 1335331)) (node (lf 12953493677) (lf 900815594528817196) (lf 12953493677) (lf 12953493677)) (node (lf 15101321377) (lf 5460866824533992112136) (lf 15101321377) (lf 15101321377))) (node (node (lf 10403111059) (lf 3195173) (lf 792723699739787300) (lf 10403111059)) (node (lf 10920724715757726105608) (lf 109964250579008) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1859779) (lf 74772159815688) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 1071931485487497224) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 3424597) (lf 122052099571782) (lf 101715094446217)) (node (lf 16040468655) (lf 810734804009386014) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1071955127537877012) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 1152998479011381260) (lf 2007219) (lf 2007219))) (node (node (lf 52231030431771) (lf 3539327) (lf 52231030431771) (lf 52231030431771)) (node (lf 9002839869819446395028) (lf 9371810764144247308312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586587) (lf 107760126050372) (lf 6107586587) (lf 6107586587)) (node (lf 9372081034554964132026) (lf 9445804900524521013262) (lf 9372081034554964132026) (lf 9372081034554964132026)))))) (node (node (node (node (node (lf 286725) (lf 1711438235534573676) (lf 84672327663636) (lf 286725)) (node (lf 88521357615255) (lf 107213659177000) (lf 88521357615255) (lf 88521357615255)) (node (lf 516119) (lf 1135039057694261272) (lf 516119) (lf 516119)) (node (lf 2056411) (lf 135802840023108) (lf 2056411) (lf 2056411))) (node (node (lf 110512261243017) (lf 141303419248833) (lf 882790194058133530) (lf 110512261243017)) (node (lf 15235063971) (lf 878297596123529256) (lf 15235063971) (lf 15235063971)) (node (lf 16980123805) (lf 1035937877001551916) (lf 16980123805) (lf 16980123805)) (node (lf 17248821409) (lf 9445363544462503018504) (lf 17248821409) (lf 17248821409))) (node (node (lf 15944596496403) (lf 3424553) (lf 882795691616272420) (lf 15944596496403)) (node (lf 97318121824393) (lf 1035935129564659776) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 9127223304) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 129751499767816) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 12416393353) (lf 3408215) (lf 14898937926) (lf 12416393353)) (node (lf 16040452263) (lf 1026907586123563038) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 792718200235491354) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 129751768203276) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1089541) (lf 16980549869) (lf 7231916391796985692180) (lf 1089541)) (node (lf 8191210140627843104918) (lf 136352529252472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9076653869361316282518) (lf 1135039057962696732) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008926177527169180) (lf 1466438) (lf 1008926177527169180) (lf 1008926177527169180))) (node (node (lf 95118293082253) (lf 3178761) (lf 1153006175592775706) (lf 95118293082253)) (node (lf 88255274414891845003001860) (lf 878307491996762156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341807) (lf 1026930678283665460) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918501) (lf 8707529810309797806088) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 7822122132367603810436) (lf 3506485) (lf 122056797306916) (lf 7822122132367603810436)) (node (lf 128654538801314) (lf 1026937276360065108) (lf 128654538801314) (lf 128654538801314)) (node (lf 876623) (lf 882782497342382092) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 666609716033650700) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981871590655615122) (lf 3391845) (lf 17180917840) (lf 981871590655615122)) (node (lf 106114751783085) (lf 1144019868133081152) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745045) (lf 738678303241830432) (lf 1745045) (lf 1745045)) (node (lf 7852433461) (lf 693632413309550606) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074117765) (lf 9445881521099734106302) (lf 1071938082557181972) (lf 11074117765)) (node (lf 10625756950164884652056) (lf 131954482806808) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953526441) (lf 900814494748737576) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 129749620490291) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 783713206245908614) (lf 3358995) (lf 792721500716531744) (lf 783713206245908614)) (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1144037464077221984) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 738665111048454152) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14429642899) (lf 3408193) (lf 1153018270220599344) (lf 14429642899)) (node (lf 15906218149) (lf 131956429316192) (lf 15906218149) (lf 15906218149)) (node (lf 1679557) (lf 1153057303689166860) (lf 1679557) (lf 1679557)) (node (lf 140203773452463) (lf 9445453618654073847820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86322065875085) (lf 3309935) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084346957107568115856) (lf 139654084034686) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711868629) (lf 1112496871106445348) (lf 16711868629) (lf 16711868629)) (node (lf 2040055) (lf 792711605111881742) (lf 2040055) (lf 2040055)))) (node (node (node (lf 10134610055) (lf 14167680482238152835136) (lf 87971265249306) (lf 10134610055)) (node (lf 123705863938193) (lf 1144021518205829148) (lf 123705863938193) (lf 123705863938193)) (node (lf 16845856923) (lf 1117002670025932840) (lf 16845856923) (lf 16845856923)) (node (lf 53332689952801) (lf 15972810803) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 792713258540826760) (lf 3326235) (lf 10738073632) (lf 792713258540826760)) (node (lf 8486285992611741450374) (lf 1135014320561684532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559281) (lf 1135039062794535012) (lf 17248559281) (lf 17248559281)) (node (lf 7449960547) (lf 8781532959386884407304) (lf 7449960547) (lf 7449960547))) (node (node (lf 10330428900450345598984) (lf 3162443) (lf 1071964470836330564) (lf 10330428900450345598984)) (node (lf 61026184060967) (lf 1135043458626453624) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731087) (lf 98416223371284) (lf 7449731087) (lf 7449731087)) (node (lf 140753663541424) (lf 9445615748240659480588) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 18144022454287) (lf 3539321) (lf 18144022454287) (lf 18144022454287)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950489) (lf 882802288551682096) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 9530114062) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050875) (lf 720657309608706068) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 107214867136570) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515687) (lf 1080956280014962716) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 13154312260) (lf 14967070875) (lf 14967070875))) (node (node (lf 7379454317793297612932) (lf 9482770506746634698944) (lf 8707745992987516633114) (lf 7379454317793297612932)) (node (lf 24741763391523) (lf 109964250382376) (lf 24741763391523) (lf 24741763391523)) (node (lf 16979959965) (lf 1080987067414741036) (lf 16979959965) (lf 16979959965)) (node (lf 7181492323) (lf 6493893499862860808200) (lf 7181492323) (lf 7181492323))) (node (node (lf 46731190542357) (lf 3440941) (lf 9445615761434799013924) (lf 46731190542357)) (node (lf 101716705222793) (lf 1144021520621748288) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 1112518859460280328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399468076) (lf 9445795890026731372552) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 32437673631771) (lf 3539287) (lf 15838576710) (lf 32437673631771)) (node (lf 131403384938639) (lf 109962438246440) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 1112496870435356698) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859763) (lf 9445795892225754628108) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630585349) (lf 70927023726687) (lf 96766955749396) (lf 4630585349)) (node (lf 1318945) (lf 878288798956634136) (lf 1318945) (lf 1318945)) (node (lf 3825639449) (lf 900812295054360606) (lf 3825639449) (lf 3825639449)) (node (lf 1135030265628426396) (lf 130849266253875) (lf 1135030265628426396) (lf 1135030265628426396))) (node (node (lf 918828892453707908) (lf 3178765) (lf 129752707727386) (lf 918828892453707908)) (node (lf 125906229436579) (lf 1008913530458210348) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 1144046258828066868) (lf 8523341871) (lf 8523341871)) (node (lf 13134604253569890156580) (lf 7231817306008113594376) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7822230220957885309060) (lf 3424567) (lf 130852890460196) (lf 7822230220957885309060)) (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 135799081844748) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438324327) (lf 6051225687487578062860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1286173) (lf 3359079) (lf 129757271130206) (lf 1286173)) (node (lf 132503030849705) (lf 16107765904) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 87968916832288) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 7231844330904412749838) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 13221798021) (lf 2105473) (lf 1062930883168305172) (lf 13221798021)) (node (lf 88521357631633) (lf 878294296783290396) (lf 88521357631633) (lf 88521357631633)) (node (lf 16711622825) (lf 9371729708147047514152) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 130853897093200) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 927837191354310790) (lf 3227925) (lf 882793492593016864) (lf 927837191354310790)) (node (lf 3154452519) (lf 131954482987054) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 1144040762612105318) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029808136231) (lf 8781388844198808289288) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7895918115861830975622) (lf 3522881) (lf 122057602613296) (lf 7895918115861830975622)) (node (lf 11879686309) (lf 1035953271707844708) (lf 11879686309) (lf 11879686309)) (node (lf 1679501) (lf 882803942785318926) (lf 1679501) (lf 1679501)) (node (lf 8855513644349823500462) (lf 90169349013516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361549) (lf 3391859) (lf 10537361549) (lf 10537361549)) (node (lf 8855301943827497287824) (lf 6198817661073102192664) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101255833) (lf 98417297195044) (lf 15101255833) (lf 15101255833)) (node (lf 2039929) (lf 8781442890692871716878) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740061028098481635332) (lf 141304359002305) (lf 738675006653104154) (lf 9740061028098481635332)) (node (lf 123708011454609) (lf 109964250300446) (lf 123708011454609) (lf 123708011454609)) (node (lf 16980123835) (lf 8486511172588747358248) (lf 16980123835) (lf 16980123835)) (node (lf 1585320401457250336) (lf 17180917811) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1204243) (lf 3359007) (lf 122056528871456) (lf 1204243)) (node (lf 26940786663433) (lf 963877535123947578) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197630113) (lf 806222407751811080) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846266603) (lf 9127378952) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893333) (lf 3178833) (lf 8781650085962545086532) (lf 10268893333)) (node (lf 61027123585039) (lf 756688309945958424) (lf 61027123585039) (lf 61027123585039)) (node (lf 130856783569038) (lf 81371847065620) (lf 130856783569038) (lf 130856783569038)) (node (lf 1007699) (lf 1062926485121712140) (lf 1007699) (lf 1007699))) (node (node (lf 52229017165847) (lf 3391869) (lf 52229017165847) (lf 52229017165847)) (node (lf 11363716796102272647188) (lf 8412499007516312977432) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117015867253227672) (lf 98418102501424) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114833147) (lf 8707863079980758712334) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597573) (lf 2072827) (lf 6493992585651732906004) (lf 1597573)) (node (lf 122608365609119) (lf 116561319952468) (lf 122608365609119) (lf 122608365609119)) (node (lf 1466535) (lf 1080959578549895196) (lf 1466535) (lf 1466535)) (node (lf 16980336797) (lf 1153029268759904324) (lf 16980336797) (lf 16980336797))) (node (node (lf 122891) (lf 3195139) (lf 10335338522) (lf 122891)) (node (lf 29140078370853) (lf 1026927928699289640) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671697289372) (lf 9371756733043346669614) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15369789603) (lf 8707502788712033533960) (lf 15369789603) (lf 15369789603))) (node (node (lf 83418980732527781374738436) (lf 3522863) (lf 1062939679261245476) (lf 83418980732527781374738436)) (node (lf 828755251310133384) (lf 125357748936804) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504854511682) (lf 1153057303420731400) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 78074720927756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85232590957989897477251082) (lf 3277151) (lf 1153051255569743942) (lf 85232590957989897477251082)) (node (lf 26941189365801) (lf 109962840899630) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745107) (lf 135800021450778) (lf 1745107) (lf 1745107)) (node (lf 8121131109) (lf 7231790287708884205582) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2483200005) (lf 115457138711701987074490430) (lf 107762072190996) (lf 2483200005)) (node (lf 35736342749209) (lf 878300893584719896) (lf 35736342749209) (lf 35736342749209)) (node (lf 8120705081) (lf 9150341752166807830558) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 140754065293382) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9961593105863866925062) (lf 3293453) (lf 9445804907121590779930) (lf 9961593105863866925062)) (node (lf 125906229469349) (lf 131952938606636) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 1144024269400817728) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 9445426594857286320136) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 5838675991) (lf 3359035) (lf 882802289357127728) (lf 5838675991)) (node (lf 59926403915789) (lf 131955758227542) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925325) (lf 9395658764) (lf 1925325) (lf 1925325)) (node (lf 13503516619794991923246) (lf 84671790792716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143888187405) (lf 3539303) (lf 130857722298476) (lf 18143888187405)) (node (lf 132503030833321) (lf 1008923973939626070) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 12013797408) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 7231862345302922264590) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543577607) (lf 70927023808609) (lf 8707863083279293595668) (lf 1543577607)) (node (lf 106113677910169) (lf 109964250284060) (lf 106113677910169) (lf 106113677910169)) (node (lf 1414197357364863026) (lf 900825489865179176) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9371954918371161194702) (lf 14898937907) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 88520417992841) (lf 3424537) (lf 8707745996286051516448) (lf 88520417992841)) (node (lf 11342766243) (lf 878307492533633076) (lf 11342766243) (lf 11342766243)) (node (lf 11806492703664705503264) (lf 1144052857240010876) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1108016365720846502) (lf 8191147077034557440008) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 18143619768329) (lf 3227973) (lf 107757508804676) (lf 18143619768329)) (node (lf 15906250925) (lf 1144039662764933220) (lf 15906250925) (lf 15906250925)) (node (lf 6376005711) (lf 12013649934) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363565) (lf 792710505600253964) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10805813389) (lf 3539315) (lf 10805813389) (lf 10805813389)) (node (lf 483379) (lf 900812294651707416) (lf 483379) (lf 483379)) (node (lf 15101239497) (lf 11006271524) (lf 15101239497) (lf 15101239497)) (node (lf 1693423836756623416) (lf 107761669537806) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1188972293469052932) (lf 141304358904001) (lf 8781388854094412939290) (lf 1188972293469052932)) (node (lf 8265006124671624773776) (lf 1026927928028200990) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12550774941) (lf 1117024660258488360) (lf 12550774941) (lf 12550774941)) (node (lf 17248821471) (lf 1153052358504087662) (lf 17248821471) (lf 17248821471))) (node (node (lf 10134659219) (lf 3391779) (lf 140748226822176) (lf 10134659219)) (node (lf 31339370061833) (lf 1116999922454822970) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 882803942382665736) (lf 581699) (lf 581699)) (node (lf 1958123) (lf 999873890375827464) (lf 1958123) (lf 1958123))) (node (node (lf 88520954912905) (lf 3342673) (lf 140750642741316) (lf 88520954912905)) (node (lf 11879702695) (lf 131951865495580) (lf 11879702695) (lf 11879702695)) (node (lf 184724396580942) (lf 16577101844) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 9395896332) (lf 2023669) (lf 2023669))) (node (node (lf 17044242358287) (lf 3359103) (lf 17044242358287) (lf 17044242358287)) (node (lf 12148056213) (lf 7896071238244798824472) (lf 12148056213) (lf 12148056213)) (node (lf 6376087635) (lf 16577331248) (lf 6376087635) (lf 6376087635)) (node (lf 17114816747) (lf 130851414065166) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335443) (lf 17249050861) (lf 8191093040436098662420) (lf 1335443)) (node (lf 122606218043535) (lf 126456924602470) (lf 122606218043535) (lf 122606218043535)) (node (lf 2023615) (lf 1080981568782778396) (lf 2023615) (lf 2023615)) (node (lf 16980287693) (lf 16576544838) (lf 16980287693) (lf 16980287693))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 999883785980477466) (lf 1206988890263601156)) (node (lf 55528894341157) (lf 1135014319756378152) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 1026930677881012270) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 666607516339306504) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 117108525703317) (lf 3375413) (lf 11006509092) (lf 117108525703317)) (node (lf 12550791341) (lf 138551888470140) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768159698950) (lf 806229005090111500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 5682263784414951669772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 102815008792731) (lf 3440993) (lf 1071978764487606352) (lf 102815008792731)) (node (lf 1369121227842879528) (lf 1144013271063314484) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295916693) (lf 16577151002) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 8781316789903305113614) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 141304358756543) (lf 81369229738004) (lf 10000343173)) (node (lf 53328528777241) (lf 954870333587488792) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526453) (lf 131954818400286) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938719) (lf 655411) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 96216999387271) (lf 3244303) (lf 8191093047033168429088) (lf 96216999387271)) (node (lf 6641602578041397330052) (lf 1144021519279570988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 1144030867007455316) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 87970057289736) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10671562903) (lf 3506491) (lf 8781532981377116962864) (lf 10671562903)) (node (lf 11879686285) (lf 1026943873429831776) (lf 11879686285) (lf 11879686285)) (node (lf 1794243) (lf 1062947927746248716) (lf 1794243) (lf 1794243)) (node (lf 132507192058031) (lf 7231844329804901122060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88521223397525) (lf 3309933) (lf 88521223397525) (lf 88521223397525)) (node (lf 106114751733905) (lf 131956697333860) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038163) (lf 1071955128343183392) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 90169483231246) (lf 991351) (lf 991351)))) (node (node (node (lf 4764852231) (lf 70926889590849) (lf 8781713109969049321492) (lf 4764852231)) (node (lf 123708011454623) (lf 1035935127148740636) (lf 123708011454623) (lf 123708011454623)) (node (lf 1532059) (lf 9371810772940340330536) (lf 1532059) (lf 1532059)) (node (lf 9371954918370892693662) (lf 15838576691) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 97316510998665) (lf 3162395) (lf 10737991712) (lf 97316510998665)) (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744801) (lf 1080989269927690336) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 882780298453483528) (lf 1925227) (lf 1925227))) (node (node (lf 31338296188937) (lf 3162439) (lf 1153029265336877124) (lf 31338296188937)) (node (lf 130303739076749) (lf 1144040762276560998) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1112518859862933518) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541484) (lf 8191237151226128269324) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312397) (lf 3424633) (lf 10537312397) (lf 10537312397)) (node (lf 1532083) (lf 9150341748868272947224) (lf 1532083) (lf 1532083)) (node (lf 14295834777) (lf 1062947929356861476) (lf 14295834777) (lf 14295834777)) (node (lf 1153058410315284664) (lf 999877188910628878) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 110510650499205) (lf 141304224686305) (lf 792718202181648410) (lf 110510650499205)) (node (lf 6644080675) (lf 1116999920575774750) (lf 6644080675) (lf 6644080675)) (node (lf 12953493661) (lf 1080962878158569516) (lf 12953493661) (lf 12953493661)) (node (lf 141302345490593) (lf 630578719320277000) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14161207443) (lf 3227941) (lf 8191147092427720228900) (lf 14161207443)) (node (lf 10920724719606218145800) (lf 954870336271843392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 98415418146824) (lf 1613893) (lf 1613893)) (node (lf 68726792478821) (lf 1152996279988125704) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10268876937) (lf 3473749) (lf 655430) (lf 10268876937)) (node (lf 97318524477583) (lf 109961767157790) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 1153019920830693396) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 122055186694156) (lf 2056439) (lf 2056439))) (node (node (lf 52228882882575) (lf 3309953) (lf 52228882882575) (lf 52228882882575)) (node (lf 516153) (lf 1026930676404617240) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 135802839941188) (lf 8255135771) (lf 8255135771)) (node (lf 2072701) (lf 6051225691885624573972) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155655) (lf 1711436586065756268) (lf 9445426601454356086804) (lf 155655)) (node (lf 88521357615247) (lf 107213927612460) (lf 88521357615247) (lf 88521357615247)) (node (lf 93696104730989123072213014) (lf 1080950782456741916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794203) (lf 999906881429028932) (lf 1794203) (lf 1794203))) (node (node (lf 6198790635083801870468) (lf 9482770506747171700960) (lf 882790194729222170) (lf 6198790635083801870468)) (node (lf 1368227) (lf 878300894658461736) (lf 1368227) (lf 1368227)) (node (lf 12148121757) (lf 131954818514988) (lf 12148121757) (lf 12148121757)) (node (lf 6913040483) (lf 5460875831733246869512) (lf 6913040483) (lf 6913040483))) (node (node (lf 46730922074131) (lf 3457321) (lf 882795692287361060) (lf 46730922074131)) (node (lf 101716705222821) (lf 131954483134528) (lf 101716705222821) (lf 101716705222821)) (node (lf 125908377215173) (lf 12013600776) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639370194860933164) (lf 130851011411976) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 1062971565098647622) (lf 6789122479188201341064)) (node (lf 12819226767) (lf 131951999713310) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 792718204798894106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 130851279847436) (lf 2056403) (lf 2056403)))) (node (node (node (lf 872488965) (lf 2072821) (lf 792714902975676436) (lf 872488965)) (node (lf 8191210140627843104910) (lf 138551552508028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515577) (lf 1144046257217454108) (lf 1515577) (lf 1515577)) (node (lf 1135030266031145116) (lf 974918) (lf 1135030266031145116) (lf 1135030266031145116))) (node (node (lf 918820095555379332) (lf 3211529) (lf 122056126218266) (lf 918820095555379332)) (node (lf 88255274414894044026257412) (lf 109962705862667) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 1144024268595511348) (lf 4228341791) (lf 4228341791)) (node (lf 59930162274341) (lf 8781316786604770230280) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7822230220957885309074) (lf 3522869) (lf 8707863092075386617892) (lf 7822230220957885309074)) (node (lf 128655344124076) (lf 1035944475614822484) (lf 128655344124076) (lf 128655344124076)) (node (lf 647179) (lf 882803942651101196) (lf 647179) (lf 647179)) (node (lf 9298226494919463764140) (lf 8191020978444014092300) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981886983952629915) (lf 3424613) (lf 1071986461069115472) (lf 981886983952629915)) (node (lf 132503030849709) (lf 123158725263456) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443416773) (lf 882803943993278496) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 84671925010446) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13221601413) (lf 9445881521099733975230) (lf 1153002877057810452) (lf 13221601413)) (node (lf 10625756967207516225564) (lf 1116999920173121560) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953526425) (lf 1080958479843557416) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 129754385449040) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 927828394321764486) (lf 3490067) (lf 8191147090228696973344) (lf 927828394321764486)) (node (lf 8412526040113757855876) (lf 1008913530592428078) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356162593) (lf 131956697792612) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820014244) (lf 8191093033839028895752) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10671546503) (lf 3440961) (lf 11811815472) (lf 10671546503)) (node (lf 1417357) (lf 1117015865977405536) (lf 1417357) (lf 1417357)) (node (lf 15906480325) (lf 1112473779885522958) (lf 15906480325) (lf 15906480325)) (node (lf 140203773255855) (lf 7231862344203410636812) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (node (lf 8855301943827497320616) (lf 1144050654458658936) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150809) (lf 98417297113124) (lf 14430150809) (lf 14430150809)) (node (lf 2089207) (lf 8191147080333092323342) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11208351879) (lf 141304359002361) (lf 6493992588950267789338) (lf 11208351879)) (node (lf 123708011454621) (lf 878294296917508126) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953542837) (lf 1144024267790204968) (lf 12953542837) (lf 12953542837)) (node (lf 70925010329633) (lf 15973376110) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 792721505079378060) (lf 3391773) (lf 1062937480238071840) (lf 792721505079378060)) (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 17248559265) (lf 16576544819) (lf 17248559265) (lf 17248559265)) (node (lf 8255299691) (lf 9445615746041636225032) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330428900450345582600) (lf 3195211) (lf 1153029265336959044) (lf 10330428900450345582600)) (node (lf 34637904994319) (lf 1144050657881211000) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845519) (lf 135799618715668) (lf 16040845519) (lf 16040845519)) (node (lf 140753663525040) (lf 76971183226892) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 34636831121435) (lf 3187075) (lf 34636831121435) (lf 34636831121435)) (node (lf 11363716797751741530148) (lf 7084333434206809341976) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711753881) (lf 882802291974373424) (lf 16711753881) (lf 16711753881)) (node (lf 8523833451) (lf 1062927584633421838) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1106053) (lf 17249050875) (lf 87970862596116) (lf 1106053)) (node (lf 122606352326807) (lf 107215269789760) (lf 122606352326807) (lf 122606352326807)) (node (lf 1515671) (lf 1080958479038251036) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 16577495108) (lf 14698569883) (lf 14698569883))) (node (node (lf 7379454317793767399558) (lf 9482770504547611443392) (lf 8781532969282489057306) (lf 7379454317793767399558)) (node (lf 55528088969251) (lf 954870334661230632) (lf 55528088969251) (lf 55528088969251)) (node (lf 864793395117523100) (lf 1135039059036438572) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6913024035) (lf 7231763262812585050120) (lf 6913024035) (lf 6913024035))) (node (node (lf 46732801155093) (lf 3408175) (lf 90165322760228) (lf 46732801155093)) (node (lf 6789194545579406164104) (lf 116561655914580) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670170696942895236) (lf 1071955126732570632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057873125) (lf 6051171644292049518604) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 50029859676187) (lf 3490139) (lf 15972810822) (lf 50029859676187)) (node (lf 131404458745999) (lf 1026913083681701928) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287650685304900) (lf 98416626024474) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9224480056518695862450) (lf 9445804899425009385484) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1409392645) (lf 115457138711704186634747998) (lf 8707655917696434176020) (lf 1409392645)) (node (lf 18144022470681) (lf 878294296514854936) (lf 18144022470681) (lf 18144022470681)) (node (lf 8120639541) (lf 8264898036627138740254) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 130853897093190) (lf 1826911) (lf 1826911))) (node (node (lf 1171471) (lf 3195149) (lf 130852219371546) (lf 1171471)) (node (lf 95119098552453) (lf 1026927928967725100) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 1144024268998164538) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 693629114774667272) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1237015) (lf 3473719) (lf 140748495257636) (lf 1237015)) (node (lf 26941055082509) (lf 1144030866671910996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 98415686582284) (lf 1695949) (lf 1695949)) (node (lf 61030076833839) (lf 7231817308207136849932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18143888236565) (lf 3408231) (lf 130856782774366) (lf 18143888236565)) (node (lf 106114751783057) (lf 136352864796792) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295802005) (lf 135800424103968) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 720654011073822734) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7231862348606289805445) (lf 70927023841401) (lf 1071938082557263892) (lf 7231862348606289805445)) (node (lf 106113677910173) (lf 878296495806578716) (lf 106113677910173) (lf 106113677910173)) (node (lf 16711622809) (lf 7084360464600666636328) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 135805658841168) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 79724190736521) (lf 3277077) (lf 882793493264105504) (lf 79724190736521)) (node (lf 6912548903) (lf 1116999921649516590) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238511067168) (lf 138554572865660) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13208400242012121219110) (lf 9445471630853560107016) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1253401) (lf 3547567) (lf 129754184122416) (lf 1253401)) (node (lf 97318390243469) (lf 131956697751652) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 1112496869630050318) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762365821102) (lf 8781388846397831544844) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1286299) (lf 3424627) (lf 1286299) (lf 1286299)) (node (lf 8855301943827363070096) (lf 1080950782188306456) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711868617) (lf 90167940087844) (lf 16711868617) (lf 16711868617)) (node (lf 1693423836756623476) (lf 882783596988366862) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1188963496369373188) (lf 141304358969585) (lf 8191093043734633545754) (lf 1188963496369373188)) (node (lf 7084274890716363292816) (lf 954870333990141982) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12550840493) (lf 1080987067146305576) (lf 12550840493) (lf 12550840493)) (node (lf 1585337444088922144) (lf 17181335680) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 1812111379) (lf 3490079) (lf 8781650066171335786528) (lf 1812111379)) (node (lf 31339370061861) (lf 1008913531397734458) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602264933327044768) (lf 806225706286743560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941739) (lf 1062924286098456584) (lf 1941739) (lf 1941739))) (node (node (lf 88520954929289) (lf 3211601) (lf 9445732872617296904260) (lf 88520954929289)) (node (lf 11142112670088899641358) (lf 131951597060120) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184724396580942) (lf 135799618797588) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007667) (lf 1071933684510670860) (lf 1007667) (lf 1007667))) (node (node (lf 34636831121423) (lf 3416479) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622757) (lf 9371729699350954491928) (lf 12416622757) (lf 12416622757)) (node (lf 1117015867253129368) (lf 96765009854512) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599019) (lf 8781650056275731136526) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204359) (lf 141304224719085) (lf 7231862348601457147924) (lf 1204359)) (node (lf 87421577519247) (lf 117660831580246) (lf 87421577519247) (lf 87421577519247)) (node (lf 1466519) (lf 1080966175619760156) (lf 1466519) (lf 1466519)) (node (lf 16980386005) (lf 5369282611) (lf 16980386005) (lf 16980386005))) (node (node (lf 221195) (lf 3227907) (lf 1062934181703106586) (lf 221195)) (node (lf 55528357437477) (lf 1035935127954047016) (lf 55528357437477) (lf 55528357437477)) (node (lf 1135009372759752860) (lf 9150422825756193669166) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 15504007331) (lf 6051198663690790535176) (lf 15504007331) (lf 15504007331))) (node (node (lf 83418980840614172431630340) (lf 3178801) (lf 1071946878650204196) (lf 83418980840614172431630340)) (node (lf 828759099802173576) (lf 126457260564582) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027664488512300269574) (lf 806222408020246540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057823917) (lf 8707502790911056789516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 85232590957988797898440714) (lf 3318163) (lf 1153052355081388102) (lf 85232590957988797898440714)) (node (lf 35737416622125) (lf 864790094165835828) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916741) (lf 1112511164086730778) (lf 14295916741) (lf 14295916741)) (node (lf 8121131093) (lf 666610815545278478) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630683653) (lf 141304358985967) (lf 8707745989688981749780) (lf 4630683653)) (node (lf 53328528793625) (lf 878304192119652376) (lf 53328528793625) (lf 53328528793625)) (node (lf 3825541145) (lf 6641602572536254922782) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 122057803939920) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9961593105864873598986) (lf 3326221) (lf 6493992592248802672672) (lf 9961593105864873598986)) (node (lf 125906229502117) (lf 131954482970668) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 9298167925027583557696) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 6493974564656153624584) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5838659603) (lf 3391803) (lf 8191237171017337569328) (lf 5838659603)) (node (lf 1351139265060642852) (lf 1117010368419266646) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1695939) (lf 12013633548) (lf 1695939) (lf 1695939)) (node (lf 13503584176538449985582) (lf 8707556834106585333772) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1279039888305635348) (lf 3178861) (lf 140753327095916) (lf 1279039888305635348)) (node (lf 106114751766673) (lf 1144031962760986710) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 10738393120) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 738668408912248846) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617319431) (lf 70927023808577) (lf 129752305074196) (lf 2617319431)) (node (lf 123705863954585) (lf 954870333855924252) (lf 123705863954585) (lf 123705863954585)) (node (lf 11585104751532957909018) (lf 7896071247040891846696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265145767599913156766) (lf 14899634270) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 97316511015049) (lf 3473689) (lf 8781532972581023940640) (lf 97316511015049)) (node (lf 11745435815) (lf 109964250480692) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268019740704) (lf 1144046260975550548) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 135255434215590) (lf 96766150443016) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 18143619751945) (lf 3260741) (lf 999906875724578884) (lf 18143619751945)) (node (lf 130304007577741) (lf 131956831969382) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 16577052686) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 96766418878476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805813389) (lf 3252619) (lf 10805813389) (lf 10805813389)) (node (lf 417827) (lf 8264898033328603856920) (lf 417827) (lf 417827)) (node (lf 16711950549) (lf 12013830180) (lf 16711950549) (lf 16711950549)) (node (lf 17249018101) (lf 8707745986390446866446) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 84122371432583) (lf 141304358772929) (lf 9445471640749164757018) (lf 84122371432583)) (node (lf 8265006124671624741008) (lf 1035935127282958366) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16980074669) (lf 1135039058768003112) (lf 16980074669) (lf 16980074669)) (node (lf 15101321377) (lf 1153057310265835630) (lf 15101321377) (lf 15101321377))) (node (node (lf 10403094675) (lf 3457315) (lf 7231916400593078714404) (lf 10403094675)) (node (lf 10920724719606218145828) (lf 1135014320964337722) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1614019) (lf 98415418064904) (lf 1614019) (lf 1614019)) (node (lf 1925347) (lf 9127460872) (lf 1925347) (lf 1925347))) (node (node (lf 101715631349909) (lf 3375445) (lf 9445795923012080205892) (lf 101715631349909)) (node (lf 12819243183) (lf 756691608480841758) (lf 12819243183) (lf 12819243183)) (node (lf 22549364817) (lf 1062947928283119636) (lf 22549364817) (lf 22549364817)) (node (lf 2056437) (lf 1062926485121794060) (lf 2056437) (lf 2056437))) (node (node (lf 34636696870927) (lf 3383707) (lf 34636696870927) (lf 34636696870927)) (node (lf 16443154597) (lf 8265006119719660945432) (lf 16443154597) (lf 16443154597)) (node (lf 8255168603) (lf 107756837699635) (lf 8255168603) (lf 8255168603)) (node (lf 17114816731) (lf 140747018862606) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 1597587) (lf 17249050861) (lf 90169885884436) (lf 1597587)) (node (lf 122608365592719) (lf 16107307019) (lf 122608365592719) (lf 122608365592719)) (node (lf 1368215) (lf 1080987066340999196) (lf 1368215) (lf 1368215)) (node (lf 16980287645) (lf 122057803939910) (lf 16980287645) (lf 16980287645))) (node (node (lf 1206988891270258698) (lf 3514795) (lf 10335420442) (lf 1206988891270258698)) (node (lf 88253503491431971867082756) (lf 1144021519011135528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 1144024268192858158) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520101) (lf 666607517010395144) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 117110136316053) (lf 3391797) (lf 1062939679261327396) (lf 117110136316053)) (node (lf 15772016813) (lf 139651400097918) (lf 15772016813) (lf 15772016813)) (node (lf 13490495625) (lf 806232303625043980) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 6051198665889813790732) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 102815008776339) (lf 3490145) (lf 1153043558988234832) (lf 102815008776339)) (node (lf 1369129474381430828) (lf 131953878761530) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112149942421) (lf 1062947928685772826) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 6051225688587089690638) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 140204578824415) (lf 999880487445512212) (lf 11074084997)) (node (lf 53330676293661) (lf 1008913529116033048) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416622761) (lf 1144024267119116318) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 1466448) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 96217938927759) (lf 3260687) (lf 90170691190816) (lf 96217938927759)) (node (lf 8412526040113757855906) (lf 878300895061114926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1144031966519083094) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 8707583853505326350344) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10268893319) (lf 3522875) (lf 96762392526896) (lf 10268893319)) (node (lf 15906250925) (lf 1035951072684589152) (lf 15906250925) (lf 15906250925)) (node (lf 1925315) (lf 1112518859728715788) (lf 1925315) (lf 1925315)) (node (lf 140203907735759) (lf 720652911562194956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521223397517) (lf 3342701) (lf 88521223397517) (lf 88521223397517)) (node (lf 132504104607913) (lf 131956831551590) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038103) (lf 1153057305031344160) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 8707601871202370748430) (lf 1040503) (lf 1040503)))) (node (node (node (lf 9597689991) (lf 70926889394241) (lf 9445804903823055896596) (lf 9597689991)) (node (lf 106113677893785) (lf 131954482839580) (lf 106113677893785) (lf 106113677893785)) (node (lf 2056379) (lf 954873083440300072) (lf 2056379) (lf 2056379)) (node (lf 9371950412022486253726) (lf 15839158380) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 97317584773261) (lf 3195163) (lf 1062937480237989920) (lf 97317584773261)) (node (lf 15503515811) (lf 1035935128759353396) (lf 15503515811) (lf 15503515811)) (node (lf 12953526449) (lf 1135039062526099552) (lf 12953526449) (lf 12953526449)) (node (lf 7449976939) (lf 882780299124572168) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330320810210796666888) (lf 3211591) (lf 999906875724660804) (lf 10330320810210796666888)) (node (lf 15906218125) (lf 136355549569144) (lf 15906218125) (lf 15906218125)) (node (lf 5302181903) (lf 806229005626982420) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011731837104) (lf 107761535320076) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1286293) (lf 3449251) (lf 1286293) (lf 1286293)) (node (lf 1466531) (lf 9297915701458217795608) (lf 1466531) (lf 1466531)) (node (lf 16711852185) (lf 1112519960850972708) (lf 16711852185) (lf 16711852185)) (node (lf 2056315) (lf 9530032142) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92919001391241) (lf 141304224686273) (lf 8191147086930162090010) (lf 92919001391241)) (node (lf 10699552943005363372067) (lf 1135014319085289502) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 16980123829) (lf 900825490133614636) (lf 16980123829) (lf 16980123829)) (node (lf 2105569) (lf 630578719991365640) (lf 2105569) (lf 2105569))) (node (node (lf 14161240211) (lf 3309861) (lf 96768029491236) (lf 14161240211)) (node (lf 10920724719606218129416) (lf 963877535526600768) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1459221260487139394) (lf 74774777298952) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 59930565189677) (lf 122054918258696) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 101715631349897) (lf 3490133) (lf 129749620490310) (lf 101715631349897)) (node (lf 105015240155279) (lf 954849992085504030) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1153057304226037780) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8707863078881247084556) (lf 2023651) (lf 2023651))) (node (node (lf 52231030431759) (lf 107212585435160) (lf 52231030431759) (lf 52231030431759)) (node (lf 466983) (lf 131954818351128) (lf 466983) (lf 466983)) (node (lf 12765696389844703002650) (lf 107757508788275) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70926889607277) (lf 7231817312605183361044) (lf 70926889607277) (lf 70926889607277)))))))
set_option maxRecDepth 524288 in
private def p40987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7637c9358a6b70a2401153598dee1e3a9abc24326ab23744f388f0a6a7017c06780c8a6a30e2c98f52af8c024aba9a7c0cf24114d3633f8628a6974d1c2a1534987161d4a9a3c6f30de21e3a9a2c32b003203329a1c555230946264e591810ac245ea4e5c5570aaa46224bcc9cb12f14d060e98624a67f007c2a1533d8c1a069a99dc2890655206e33e881a9083210432d53398fe60caa99bc83b0e9d48662a29218a643011499053358a864cce27d878ea663180498c532f86864872996c28306454cae14182bca52306fc94880a6a653137413b52918a660692293c5270a464a42993c17501114c9600881a8a62f0a0c98b48b7928222da991c5a10c494c861a180ac91e7270c479531f8dea1d3a98ec5a50c494c6e06892f9001e031a98cc6f50a854c5e1a182bca62b180432d531381960334988c05f01d54c3e300930d907619d432d530b87164c2637a921ca60f017c06780c6a60b03dc90d530380be03540635301804e4bc297fc45125fb1bd419552fb81ee18340d252f98a9a034497bc1d7014d4bd6013809ca5e7246c4b952f18a4a4b4a977c7cb0f8e197a976c7cb0f8e1952975c53507060a1c19252e983b209e2973c0d925cb0e0406452e3804e01c2970c45d034d4b7e0d892bb01de4a32471c9c311c54b762d281df0c4d4b6e141832a903720ec32d480f901e206c3c752d988be1fea96bc34125ab0a0c16052d3a5960272968c1790b520492275c34d0789137626e84eb08494b3e29892cd87c20f7c01152cba3a21c22964c7fd0e114b1e448874111154b161c580c89237265c48d52c38426195a944c03325114b0600892bf8a9e02b295ec04b0a8a16bc28551f98a9647e295dc093005e06d404d52b9841a084421251bb859e46ea95bc02f0142474438349bd932e26f232ec5490159196632e85390cb11cfe29d85410cad1ce639f87390a8548fe3e384bd247d211e3e388468a1f010428f850ea56b169431552b380de22e645c89e711494ac6207840b04554abe33b862892d725ac29652ad92a625ba955c03325530274953c571254b22dc4a08974a54722c4934c0711153275c45449f5a4d227d2950c8bb253f27a44dc5243a4860fa294ec5ef0bd621bc94dc7ab0fb94a6625b887509dd115e1ea818d08ad4a5e1ea8456a52b27dc4fa47dd8f8a11343ee52938bf207e40c9441b883613ba948c0ef03254a3e943809c92a727a44a9528d83264a2e8ea88aca513026c2809287916e25044ad528592c2275c45e52838f8246ea4a6c94d129e27ca940c17d011124864ef89209fff043c1f4493593ee24d216dc2db0dad247e8058f2103623ffa44ec89d123e0fa293fc10f206949f692c83e8a49349241f4527b8f8a1f7293cc181011148d63e29234a4ef060413952758b2a1e3a92dc7bd085e496a939c7c5089a48d2938c7bd0f2e47243e98983a4d2260a8f0c2f7080e478448049278f660fea450c8a1124d0fa61e983e8a4df1f1c3f68842a4db27bc4bc526ba4c6058a922c7c9248924a620387d3125249a64fb89d8a4c310e43de9260920f27244835267928e27764ef89dca4cb0594931c89f13c5498617e87d324bf241c4e489e0a4bb10e43de83d30f320a5492dc7d307ce496692089daa4af0a54804466d91b619b445089a2844f169409542238446106c113525587761d9a929c8a1129923564ef88d4a4a3040c0b0524f931226c64e489b0a49b1f143d49245081a1f72925c7c50f5a110c3ee5249a48e05824e5c9ef11a5228e45189cb0ee5491e92088d2a48b1a4436b5243928a49064f7891ea47f1fe4423523d914624a42034905928e277c48249ad93ee26b291dc1612473101c8f088d0a46f23544ef8946a46b1e9c3ee5233886e0bf40b289071392235a46cc7b707f5227e44f88d8a4630f743e387f90f1d0fee1ed83faa45f1294916c7e508a948ae14b82f6a45326b44fb8900a44f27dc4c152258fda2112911c6ef243948863408179243f074c13c521d85060c92467c9c3119d486e30381a48d8f10d42178c4e8d831b043bc86c6a433074c2d78624a42f03dc0d2521583ae484e02380a6a4231ed435e520f88960c5a906c35d0a9e0114054520b937625564eb89548b771f0c2dd52098a9a010c0ee80a6a40f0dcc203891113be24b2902c0470a9202a2901c34f0151244e4e4891286330b6c36c43138626103418c46d585c61a4436a520180620cbc04e8919873a22bc4f48918a3ff0dec3a64899813a22c444c89550a0547f627986a70a0547ee27986a70072140a8fcc6ef0a8547de3748542a3eb256447fc99711fd116e22d8209034547ce1b491eaa3e318342a148fd806223f404ec093013947be01c91ed85e2016403851eb812a02d28f4c3790191479e22384eea3cb27bc4e6495d93ce25728f1c407123a47864fb8928a3bf0c2404551dd80ba02d2435c4c30fda21aa8edc8ad23b3279c45c51d782de10928eac9e711b9474e46f89e9117547464de8997116923f615188b113ae23f28e7c401080a134a8e6c79d1005267e4d0899ea397127422ac3d508a947262bc85b890d71f1c326886b108d471e2b580cca38b128411c84d68e8b1f1c3a291c385c61b6a0a0c5c1028217c28e0c429237f0f4c14e83e699b71f043e18cda992f127424f8c96a37b10a426851bb8d0e1b3a3e7c7bd0f9d2fce214843317e5) (q (ReplayFast.packedGroup 6 0x167c3c753f7809614429fac01306491aee35986bb0f1d206e306881aa7e707f449953f1907622320b7c16f24b54fbe0778196a7db00fc1848086a7d71dcc49f8454a7d302448ee53b989b64ee29f3c02701354f962a2804b0b5e14429f1c5f913bd4f861ba8424a7bf014c05953dd86664bd20bbc381019505a60b4817708494ede06c83810ad6032a149c29311254ea602991eaa73b14ec1925375929a200a9a8c0f702494d1630186050d661e3a987c09d000247aa96fc27f11f14ade1b491dca52707e44e7800701654a3600e8122a5131b7c1b48736a4b70c141868424a393014c8dec8ad23b247aa8ddc97f0b1d462622889fd8ad64d12497c27f125d27de01393a893df15ac9ba46f38efa1bca4f6c093251127a604b92de93cf024c95b4899806622620a0c7cb0281277e017928c93af154c9ce49d58aa615ca4e9c79924b5274627993b69037159c40d48418ace21024e7c097252527363e091ba8da31f0436846cf8f821b3a280c4f30a011416279850489ff13cc27f450389e6140a229c3d508a516e63e185b893971f0c8e447d58f7a1f523e8c7bd0fa11f4e3de87d290671efc41948358f7e20d2417c7bf105d20c63df88308a3b13d428e4199812e06620c8c0970321065e04b8196832b025c0ca451589ea145228dc4f50a35146627a85188327025c0c940b7812a02da1f6c3d307d90f9e1e983e687d70f4c1f540b1812a02c205cc095017102ce04a80b28a2f13d428b49c9893a46f204dc0930135027e049809e8143024c05049a9934246224d3c56b26a126862a989ca929f159c98748c7929e231a49fc94f127d24564a7891491d7253c47548db929e236a498c9df126123de4ef88f692f7277c4d3494193be25ea44dc941113523964a088e491872504461492d93d224b2006c9e9001923ee4f488fa8bff26842ff4895934222524c5c9a1131525fe4d0897e91d32684474427f939209fa4d2c9c91351265e4f789cc918b27bc462499193de27b24c7c9ef134924de4f78936921727bc48548e793de239a079c9f701e523b64fb88ec92d3265c4fe489793ae225a4b0c9d712c124ae4f3892a9127279c449496793ce26423b9c9d50ee525964e987729263273c3b9492f93a21dca2ffc98f0bfd14b64b4852c925b259c296492b92ca14b2203c931080d23e6497840691ef24b420348f59256101a13fc8f704fd231e47c827e918b23d413f40f3918a03ca44ac8c701e5003644a800c9137226c0064897912e0032449c893001947762af809523b9143e27b850e85b71f2416d52258f8e4892363c4390d8d1b563e486d486331f2418c48438f8e210a5f9c43517e5212e3e3884a908b1f1c422458789f2161a285c4f70a1521263e3884882030f8408046d78f921b5a8e1c7c923851b6e3e486da8da71f2436951c18f46470236cc7c90db11a6627d86988a1313dc284451189ee1442286c4f70a1917063e585c0a7a313dc9e853918ad64e4295ec4f7257949ce43c9272a4470d149114cdb8f7a336a4e1c5890c4926564e18994a51b024c0d980ef251a02829edc01d064206a29ecc33924394f5e4a988a6a7ab0ce416053d38c0e4f3a9e8c04d0a8a16b435d8510a79f1a04991538d8c0a4e32991c54526454efe06c817526f60c3418292b9277e09ba9e6c52f0a7218929e5c7fd0c4d0df606c8207243609d400b80fb09b613a4062837d084927164cb89c4a79315149e3c4f70b4214429e2c82d0e6d4f0e2b48601258719dc96153c187021d32972c56b25c94efe95c80d909b60ea4212806501894ef6020854509ee168428f850aa777037c2a693b0a74b05d49d253b989d24eba05ac05d012a13d445388bb12be01bc03880b3016a145c09a84ab059a4ea29dbc033066a1a9c44c53b5812a229c45d806f0166053c0f18270a75f01849d753b381be15340eb93b1867a02aa9cec09327394e8606d93a0a75f018c21253a5a74a04929d6c0df0a9a4bda9d5c6df0e6d4ea6971806f086e478290ac54501be4852488c407125a277c4888370a74f159c30086770cad4e9600b8086a45348a417b53a3a4161c1a9d0c54d03ae4e7e01d80a68bd716242da814f0d0217aa9cbc033272d4e760139396915725044555397a72e15ca9cdc54524294e662da814f0bd54e5e4b788af013502461b08324811f023c0078090a72b13dc2a285a1009a142a9c9c6f506f60c928f2c05925c50b1e203877323ca24aa15fc2c700260afa9c8c067071a03229c7c21708494e36301878ea31346242ad855d233924ce203894f1265237e4f488dea7170d0c9855389803a04a299dc6f726754e1e45388af93d222ba9c2c4f90a854e0e27b804d0a194e065808b0d10aa2c229bfc7f7108d0c7e18f8542a6fb0e1c212537b80be00f404353798716471a9bbca83154a0e6455046f38f0a1bcc36b8752a6eb032c3a0865aa6e70e2c37a832491bb237408a89e711914dc637c878ea6df0a0c194536d8dea0c9a98ec67326394dae0528b86a6d30e2c96dc6f525b527364e68772a6cf010c0e2936581ee04aa9b1c01905814d161c586f5268923be4d088eea5f7086c97d49b9937227a44b7534b8a8a4d2a465c9e9119501d60f180c680e701d40008072a6c3053c13b534b89ee4d2c311459b8b5a166c9a3534b8b5a166c9a548cd93ae23324c3c9df130d4d7e27d86f70a85) (ReplayFast.packedGroup 6 0x145c2b881550cca08f404d89ed116253ec4aa87a10a0556be06c821304ed26ae4d586aa86fb070c1be558b8c02562aad6c5410e4556ae3038624931f263c48155a98a821892ad3c675284d569602181dd0159535601494d48b6716542d194a48b3f16cc2cf55a3ab2a15c2a63c1d7298d05c60c181710849509e2b39426ab435084452559f840e09c2acec5690426031aacdd42112d956664618974ab2f24ac4b6541d81de5072acac8ab12e9564e02c946d804e51b2ac8c81d0c45563e4b08970a91f1ba43ab83810ad64e44a478722ab1b4a9404d558b8ad2195aac4c0270e0e561e8e8809cab0b4a9404e543f842650faac1c02f013952e6a5c878eab0308c41cf557f873a02dc48bd1d9122d55f633a8628a3eb47d4281557b92a24764ab055798c1a08a2abbc6e90e9d55d6461896aaae71bd4a4c55718bc64c8aab7c00900e155a60169568a8bf153ca2f42a3a3ea0a8aab5c0d32ad555b62529206aad70cf41bc80a9019214d400c8324aad347bc353940aaacf254c28155418c165502ab2c60b0c12550aab1c0390d4e1412ab0c05d0abe02ca98ec60103ba4c72aafd307097e4d4aaaec369016d54d601d9534a3e715948f9555b8a9a07340535559885e1f42aabc1e30325555631486250f621fbc3c755538b121402aa8c0ef2a1d553e3fc84bd108955360f193deaa9712ec0d4554993222002aa3c0dd06ae02a2aa2c6110c1e550e35786b50f1d05de0698176aa831be42a1553f867a03a2a9ec05329e954ee014805329aa229c45288df23b253d2a9cc1e527bd54de19e80acaa6b0374a99c33d0151507604b84f500ba0794006941caa631a9ca71552f8ce6188aa96c54b0e4505ee10b821924b610940bd937aa3d3017c8f44173830a05cc212552b915e4aea99ac811294a4cd2a94c7af0d7d549e30091f8aa4b0e341c78424a9030a0ca40552382fa017c06b93ecaa431804a8fc6730c494df61c1937caa3b087410f8424a3bf00fc02f80d723bd47a606b91e8aa37072407b81a8aa33229ca8bc8af27cd545645893e6aa270ab40115511923a0f9aa87c1e92a1b17e40c9550b8cfe188aa36c1b528da535228dc5190a36156c2dc5509871e4c4aa83c06500ce10929c7c219271d54162fd85fd2a071644a80c97f12c953fea528542a9fb0b3c91489cca9f715e42dc859124da26129aad355048953e69a391f0a9ef05b4212535183924d42a78c56329e153d60f28527016553ce0778114a9e307c405954ef81ee53b601e85a502fa0492a75c5bd0b0d53a69de80e2a9cf01742af81e50362539605991db0135538e36f8706a7ab0a0c9ea54e18a96208c2d8862aa9bf1ba48f854dda9121e3aa6dc6b927c95366029806ea9af4a1c04d54d582ae01baa69c32506520b5c25c8390a997153ca6554d1864a004c05654cf8076036c05354cd8a9e0d7402280aca9970d2c05654c9869602aaa63c54f01be0d5c05554c5865e0272a61c2890d310a4e1498118a98307e44ef54bfa94e4772a5ec375064952ee2b181f9016d0aae07b81230556008aa5cc1230f720492a5bc2130ad24c0aa5ac0d50ad64e4495c9302a967035402f92c58ad64b12a58c5a5024d52be3408270a95b1a0c31452e78ad64b9aa55c18127d952a604e9287a50e140aa53c8bb115e0272a52c6ed0dd61e3aa49c54b2925528e07781b3139d52869c9949f85121b0aa4ec75b103a1c92a4dc51906c21b243a6412d825a0a7aa4cc38b0655525e34d8502a92b13dc2a38542a9271c8ca48c727103a1d92a47d2450e9952361738070a707151c9c1548b8bbe09e2a31c56328c5522607c8586a7071ae49c15487865e0bc4a34d46923c952168ec943323b9520ea22806e825b0f8c093c12d0022049aa40c345058151fe377833f064951c62a586b70d6251c2389c5470d5e1ad4283938d0c561c4c2a1547d865e4bd2a3dc60f0f1d51e61c59222a8ef1a1c16786cf0f4251d64d7898f0d5551ce2a5871f270b208c408938d270a1e3aa38d38d0c5218944089274a8df06cca0f5465a8ca026aa36d387013551ae19791ef28d34e1c97a546792a622a4a1bd43725e926ae46d89aaa5a3012c9685465916222a4037546383f202ca9e4c04d0d724f22a30c54f0076036ca2fc34b015151762b59306a8b7035402f824b0422083492d8086a8b3207438f545786ae4812a2ac8ad0141514e02686b90a2151468ed80a0a89f032412680cc909712f43fc884aa89b14bc29d8722a89726c447c5449818e019421254478dd21d5c39154058aca5012296c8e30a5951169eb8500a88700fc06a805f061251060c08086a87f15a432d543d86f2488aa1dc5970b4e1e3a8ebc17f23ad50e64ad88b7013550de01991e5052e140aa1ac95d0a3150ce1b09222a863151c35a87270f621442a17c0410b525042a16c589022950ae4ae88a4812309ec04854298e4e187c288542790761952a12c4252847050c0a38022a8434764059541f81de064aa0ec8bb0165506e3408628a5bf1a7496f5419802e0222a0bc4c504e5505619e9392a3e3159c8f854138f6a1afaa08c51f0a15503e1888086a81b0c94193827b08a2225c4708196a6c313149b0540ba7ae140aa04c89f02c9501e9d78086a4271524909540580a647caa01c997135d500649b8944a7ff1d4c32c93fd8d924fee2da851ca7f314e41bc80ca8b3f))) (q (ReplayFast.packedGroup 6 0x50c187807b004501f6b0086070c0214f403e82b9080612ec190942304552f4e0a1802288070ae403e960117b20c6e30386010a7a598c1158423028e050cb1b831b00450ae603e96010147181c300853d09ce208424c84950c4e0f6c3dc84bb0456108c0a3814326b64e3203ec6010c0e5804958801300fa4e4c2738821093209e431381210f72028c1fd803f01c901f619d83470572100c19696010c02181c009876f0456108c20b84e710420d241a082790c4e2f4c2c486070c0217cc2a080e52cbe01f42d1938d29861cecb28964f198e2f867a686a71f092f7e9c68bd99032168c3134bd189ce2084249862702420fea15cc6012c02181c009876f0456108c20b8bd1271a1a4429c81490d360cb430186050a822f7c3a6836106f60ae440e834b2a86189c2c480250be62f6413c963f0bde148401e964497b30094b2f964485730ae45ec4bdf85722f7a201c6012c02181c009876f0456108c20b85410a72100c15c8bd1271a1a443a48bdf8eaa1d645ecc6c117a7584c023804101c92f4640c87b50c4d100eb0086010c0e004c3b7822b0292100c4108bd08163014c0584bd189ce22323b7c4bf09764bf2201c7590c02181cb0092b1045a213439584e710420d041a382790c4e222c072965f0f5601ac1fd849309760c74115812f08062f445e9876f17f22fdc5f88bf518222fea3b7c2cd086e059446888d7120e0bec3b78cbb0532328a3b7d2950f7e12b4af6876f24792f4e62e8c5717a6313c6048c59021618d48294bd1893e2f445ec843302ca48dc2694bd997b22f7c5f0879b0fc25784401899113f12f4624f8399059a0bf2201cbe708062fac5f68bef17a22fa45f28c118c6a0a6489244038866059446b889f120e252c2698403094631346508c9505320bea5f3cbe71936304464c8c4919261e6c14c8437021657cab33c5a32719599694a8998acc7107425f9636acc3156405b40a38a664c8405183fb0931597e01e804301c902e602e855f017159762ac8572acb74ab42b95659806e1402b2bc573006e57f2b2ac5410a661d5438f56538f325562b22d6510a0a25444ad91d9116e0274b2291dd1ed559468458fd51ebe45a4a609034ac9f00cc9478500ac9b150429c964b8f921f1c3a4564980a601c2b23c5410a6602b40098328ac8b3c54ac18f98ac87014cae556418092048ab1fc5410a7221c44418748ac7b47648ee563ba97658e68e989ceac6f4bf499d83df271958d69d7808c8c3b18742a29108ac671b7c2ab892aac5b014ca1088ac8c3b187488e562786661c22b01c1e30cad580627382728c3b153430e8f4d035a58b49e5c093272d18b695392ba8c3b14cc2a5854d0a8a44748958f4d2212024c01984f32c5e589c2b993cb0c3a25bc4b689710c5a22bc4a991d9115241c4a9e85032c061bfc85f892d2c0217e4892563189c60384910562fa23a58b62a99112ac4f1514884854d1e9a00cc2a5912b223a14ccb1585732a7a25bc4b6897112a6589c8ec88a90a024494b0185892c0242fab15c8b1115e25544b785010ae216243308626ac53017428c462d865a5822313c6270a6618b2b13c033012613cc45789532a7a02742818501035a0cb437f8589125a17cc2fc862b2c1241c2a9dc1af2a7558960d88333013d06862a081a10655582e45791d92c16026ab11c147027a0222b10c08901160b5c0b955478076551ab0fc82d0c894ec60f093b0ac3b112c18a52cba5960282b0dc37909c60f2ab0cc05d0a2d585e3778328ac2b1a14b09c4e704f158460138053275202cc971806f095604cc1ca82cd13ed583e1f88122ac1b22d4460809d2c17000405953cb80660274457896f1162255429985010aee15cc2c4866127964bc2b04c5350a661174b03c1a92c0b00741945603835a06d40d8901f2bf241c2b00c54d1e9a152c895852f0a6a14ccaf491090066027419990ff065a026c0d6867709c6189cb0081ad03c6084c1058fbd20e202cc05b81b300a60d8480f8ec9064e05d42398126ac0309cc13a814f01c2036476494d91f7957fe02c8516abfb4ab4280553d8066026a464c157035e03bc08a88c923b24754a9e55fb8112022c09e925a85fb10c417e55f981ee57de22e81a8aa8f153caa355f58ad64d4aaf9c3eb248e058aaf8c2cf05f51ca692582bc8e431c8429a8728abdf0b5c18849a391b6268a482c023259a0b7421242fd85fa241426b47f1826608dc0b247ef8fde1fc42a155ed895a20c2af5c00f00320b121c7c38f0422032aaf4c4f70a8a150aaf3c54d03ae189244cc4f31131579637a93d8abc71e643e955e18fc220c2aefc79d08663ffa912c86909821d0491252638f2e058493187d0abbb214caedc4a309a5576639d8848abaf128426955d5821e0582ae9c4a12ba3217421a87d12b9f499c26945258a4a57364b88572ab9715642b9959923d557263748724ab6b1fb44235575812a07e42fc9575016547f606f80aa921722c4457895523fa56d4281490385ee0cdc4858902ab8f18042b38542ab8b2044aa155c380620cd404e55c1ab1e2752adfc34f015956f633f9590ab771ff431155b98c4a18b42f987fd125626dc3845203808a480aadbc53b0e7f1cfc32a84c3108956d602c88a712be01bc0388519086e53f2ad9c9071245552eaa59216931f0bdc4c786aaab630164a36802d09e6229c4af896f00de) (q (ReplayFast.packedGroup 6 0x31ab10c4bf2c414a0601e9280ae2720f410a865aae231ea43ee49cf83f2273c8e980b8ae1f078431452f3a5e60e7aafac38b2be9000e0f281b1016e22ec45788df0136000c0c8570d807e0fbc18582bcae170e74218839eae130d1c62b570783c24c82b82c1cd01595c0e01894c4ae030cb498555f78c0e57dab7fc8270f1d4b8630381cf25c15bf6212937d08b20c8ab7dc2f1065e0e8aafcc1c72bf1595602a9654adf318a43128543104e20542ce9332adef50141b4891699db158c6764917922e0e72b79d2af102a209c33b96f2adeb0d1c05556f38c0218942ca93478f1e4d1c27d95c6ade307842a680432ddf0d1c05656ed8a7e1d4ab75d5950aed5b2e02c96cb13a95ba62b4821326355b9e3d1889cad03055cb4056e58dea1d4ab6cd6d923d55b8e29a8328a437486c2a6801101595b8629f8022adbf05f49bd5597ab2e15ba9fac33d27e95b7602d81eb01655686ad0806eadb7014c013857312de25b44b888af23b222a49f380b300de06b40f1814f04e54d9602485a507ea4d92659c85919654d8e0079362adb323044e28736adaf1574b4756d5807e4f52b69c6910da55b4619196cf803a06a2b66c55900a615ccb65d59500e15b264ea959523c95b1e0d5801d06455b1602f830d060a4ae406252e989c64ba2b61c54d039a4e7ab60c0fb040a0692b5fc3f505795af61a0921cad771834b5cc56726195ade181828105790f3e18480e1079d5ad61ad86ef2d255ace35b86b10f1d5ac627384e30ec95abe2ab855522d956c62a995b0ab5b14ccad656ad885e0faab55c379019614ec19356a987aa129c49956a7859e1b4634386d0ad4b07c461841ef83de4f7ab51c5570ae95a8622e8326a67f1844230933ead3f157cb01569d916222a4456895d00b2157403793990a2d5a6e1a2936eaad71ba42a595c726fe150aa4dc05d23b22574a4d91eaa7eb034c1bc93f50152003c009939d01914fd61bc852f0a6a4fd4ab554c98a9e5322a08c03b0a925042b4cc9b90e0d5a5e0168500ac3300cc28054038d0e1b8ca019282ac0725748ec805d2c3202cc2da9602ad2b014cb08829725c55a4e141845d06515a462a585410e2218aab47c0590a315a363fe8704ad170ccc04e49c3835a270a978c33325e15a26063827700ca019c26e568792b226f43825685a3c6577ab41c0ff0b0d5a061788072acff4a2c04d567da5160652ac8c6010cea5642b3dc6012b7b152cade55d5885a57520b3c1391395057e0b3840102bd20be3f0882eacf3007407d876f045159de2a4850aaceb00bc04d9673a54a2752ad5c1cd2b5559c603f844b2cde107c18b566f80fe112c0c3566d843606aab35c54d264159a60238510acc7014c2ac95a3ab4601ba0a0c1410bd1597e02c806eacab015c91e56518aba145ab22c01d002604a29c4c04927120b12b1fd25f0fa558de14182c4ac030fac9209600ac2715e42c8560193b6578aaf9d2a7013524a61768928858f1a1c16354d7836254f299fd33f0351530e2ab8572a9071514288535bab1e15ca959c60725271a04af35237809204a4723c01d058537b62af96189a9b01644494d498ab215c2676c1f927bd32ee0228ca3868602a2650c54d03ae02aa09dc13b0201326e41488270d7932660ef8126992b1e5c3e84c938c9a3176261884898b33ef47ea86a71fe5315e2a681e10159313e3de843b026623da626c6bb189301342884c3180a656840384c1187b60f841134c0981de00bc0a3819697f7076424a4bef8c6e53ea027c821009d2f960c080e49293244c4a442af805a502c5e8411f823e0aba027cbeb17ca013c5f7854109ce224444592c70eaa1f1c39d85a3271a028ca61832506821b025fccfdf03f2425248ac9151369013e0278be58b422faa027c77b07ba0f7c2a083290f1a2f940274bd1805a01ba03ec0330139013e3bd83dd00fa0dec20a804f17a206049074bf78ab247aa5e8c3df0a820f74194834117a12fd62ac8bd980a64acc8f54bd1809e060429e8bd900a22f449664bf19a92014c6794bd18ef610241ee81d917a12f6602783dd0ef601f41bd8bd90c02105c3038413071608ac1b0814f17e22fdc5fc8bf50b122faa5facbf529052fe6ae58cec97ef572c6a64bf5805a00ac6e14bf19c8e33f47008d511c6e364c6e68ded05e207e43538c3097df013c2ef8bea97db0e141c4842497d707645f4c8210c4d2f9e1ed83dd03b2139c410849297cb1af41a286c297b32074b2a48e392da15ca2d6c6a71ebd100e8ea91d90ac64a4a190c8af063725bc2b942b98eaa5722027c1d9009d0ace3e587c50bd9051601994d68243255428140bb828a008a051c3df05124e3203ec1212c6d013e03e80a30c06181c29e84e710420d041a3827904e6189c06a80bb041a0acc3dc85b10b5a124c080804f0642008a159c8210c4e0d1c1a0838b024258dc19086030c0e14f42d085a50202013c011414791c622cc05041218a8214e43e487c70ea5028e1c586030a8214e4192832700320f7c14480c9238e096441084990c4e1ee49c692310f8a222a03ec6070c025804958807d028e139c41084990146189c1598121055f1ee41fd414780fa18043039601028e0abc18d88190c4e139c3dc8492855f1804303960100fa051c9588013055e4bf41c2837b0621051e958853d097611a41908341067608ac13c841f028e) (ReplayFast.packedGroup 6 0x4aa152cd992f321a6c15283d11ba637ac6738bc71b961adc358854b105207649c686290d065f426f8c61128f5374e6cc97990d3600cc6f88bc70a9620a40ec92af2f6e155c2aa8dd32616396abe8c6ef28f25f3e3b287249be30a946f84d99af3238f434d80332f9e4a1c019809b1b3206c46d957cf8d3620a42a58033039e181c22d86290b1219849568504af9b0b142398726af971404956d2ad0aed06f637781bcaf9300740d157998a965e62be3c5330a821c9ab1bc04907ea58da152c2a52f7d5f06414862aaa5b15a410980caa893005401082bc9cdb15a40664e5587de0afa6d2c0f703553606297853b0e4d354eb948576974b10945cd806501ea14dc0114b9d8eee1e143614b9ba57251225cbc7cb02921092152c6ef06f250f41928019054a1d5c3ad8d53018a032429785390ad21bbc193884b064a0a1c1448ba509fa5a846c083d31b66138c1e28315087e11345cb8b9d1736215c7364d81897608b4112840f062a0f14236846b0e4e1b0c3da862a9aa71bbc1bc8325003203646d997c107b20f5401981b1013622b48ea81912a1e078c06685691ca90a963778379064a00641528d5301910a9606c83790dde5a84193943d054a0f1c236854b0e490a96173952d0d360a946d28d8103620512152c03307ae0f4c15257c591262292a50d5e5294147d62a5882903b24aba152d1f505494f162b093c4af7b1ebc3614d538a5e5ef25d2cba51aa620a42a591e90a761c9c34d8e231c7a5f0e01997b513a95f061bc96a11b315efe5d28d52af7b1bbc1bc8725064e11b41e557bb87ea0afabdcc0d70191018e0708062854700e415156c581aa5b12abac5632ae950762af941ca9eb06bca7a42ab80920aaa2ddc7990b755d76937975caeab1e94baa530f8ab24c3a4a6c85d12995a962b196a4acf359e411154c18bf25302604c1b31811498e21d9262aba71e4cae95259885e49628dfc79b237d5c4e33e9712919300a4464404f8d06013a079c3d901e522561ec8894918f0f5c463427f87ae09fa462c3d71189274e1e989d2a7f70d249fd56b7807e5ada948c0d125215cde2519736ac53157cb14572789525c9ab56c7992d595a4e1a0969297d71a0c5f553b18a9a4ec2af1c42f2bc50e3e2b5838ea9d71824a7541778ad605da98ec54d2639206e105881aa7474e8c28155a58a9a5692b83c54d2e0d5a6e377969aacef011cb3b56698a9259a208fc441023d5ece29d8724af5b140ca62d2ad2cb934163308628974b2e9468297951c792e96711854b0dde0d2441487270d362e9401984f300ba157cbd98361244637c45e38dd49793474c0cc4bc7806653125d2c3490dde152c41487250eb61d5c73297b91b325eb47368db301c2138c0ec92af09323954bae924b105a2f1c5d2885d17915ee60e7845d2d420ec424a57b7af6a15cab8bc54b2e2d5eb61ec83d503625eb2bdad2ad0a055ece04a83d907ae225c45e91eaaf630724a7757af827a08a2bd6c1e52a7a4a2c0c857ab8c0e070c31457a984124b82bd3c6810c495e96266839eaf4712cc1c857a19052116abccc6ef10521c9aa62d4c5065e22d447f9798ac0b152c41482058dde1c920dec45d2c0a068a0b7c0f702de138c0de95f908ba0cec2a0975f0652123c19382050032004c1f88904af3f1edc35e573f807e5cfabcec18125d15e6e33b8624ad7f0124b5f579987ae0f4c01882a6938758644e1953caf2f13cc4f657958ab213cc04a83d907ae014c0168573113625d2901c54924051976023865ca60b072498257938c0a550abc8c05917a15e3e2a9968eaa630cc4a98552f8c0254ba22dc607039e18aa0b7c1c108b5018e031808902de022a031c06300c2475c92d808eaf17082cbc5578d867611641bb8322af1718340e081a4a7f71bbc22c8326a64f00f499346578d924fec32b578986d24802bc3c05f01aa49e2bc2c1af0a4d5e0e0d28539018d5e06068834b19415dfe8ed8cecaefb4e1c03953b580a64ed2bbdc06f09560b3409989f6aef3152c312577791ee267433757758dde54b2bb0c5552ec15dce02994f0aa07228c4f58802a66713e4999407580a201d2344c6450d121f9e2bc87e72a0555460d79550aee3228c4f554f3835e53cab4cd69913a95dbe015976d85e25b2abb5c69b29c55da63268846aecf181c0e193ceaecb1bbc19254538a8e514aad5c54d2b550a8e1518502aec70cb419257618cca15c2ba0c0470b4259daaacc5630165260e02f80d725c91d4619780a08b7704d4aac89830b751d2e3a8853b0e954966ba092592ca55d7e07b81a2aebb212491f84b7092957961bd95e4aeb71f9440157598f460fa2babc63702cd5d560889612aea71e54ba8c4390fa15d3e21d8c94ae9b0524115574b8f261f42ba4c2cd05ed5d1e3cf83e6ae8b1e7c1f4494d886a1e4c3f284d3129a2002ba1d25309a55d063cc83e6ae7f0c24160573da52a5782b9dc7e5252d5ce62608848ae6f214cb9ac7e110655cce2ac962dac5a4f9ab98c7d1100626444ed56d98aca5b62b97c8112d6557463c995d0ae5b19dc139572b904218a2b94d52b12dd5c9e3f58832aa33009c029951900e15c9621f87b7056a0feaa8ac8972a295c8e4ea92a5013d5c860778118ae3f157ca4d571d891218aab8dd29512015c66454806cae2f20a439257159432008a948c207037e4a4405380170a5e)))) (q (q (ReplayFast.packedGroup 6 0x25bc4b888fb12a622a4b4b858930ee61e4178807300e2053c00490572b4a0774196812cb0f35bc4810587792e222a40ab807305e244aaabec8212af96126bb094c3309260448c34699af2201cc1789114850b0a1434c58498aa60164c245875a63a415ac39c55300b25a3c03882ed28e961bec378ebcaafb1804abe586fae0e3c14292987330de5bc474b58738ae6154c761586f806e14944b7897311be254c4b485010b1261c4766981130de3b1c3fe88210cca3b3c266882d10c561c61c586f526cd61be2a6981108b63b1caa88eaab0db15e4a809612b0d7530c78358698dbe1c2296ac69b25a9619e17392d5808a0d0c96a58658a9a07743155863aaa23c02c30c12b003a0b12c2fc107112551d634394750d9d615e7ab98571f0a61762928f4cb0b75d4cc2cc9b113c1615e7a184ff30ae3e1ca61802d12de254c281869b12e222a4c0f8f2902ae5e447b5548d86825232c2bc0c11d01615604b97dab09b265c4d789ccb0970fd491b5849805a2754b65896f12da25c4176895312ba22a428085032d1e57fca6a87a12506584c4d9c97f136560d64b897609c8f077c1fa85010a06162434d981b0256112c72340c1a60e0302b72c34701514c1e01d9708818334ec06044418ad61f1c3e4838b2dc9030606091470182612c220984ca5d743a4c2490ba888357d498b803b019e017c1a1828301524bac29785312abe4c1c9a98023028611020cdc41f08320a040cd5317a346612488e4441807660d498b8441010d60a6bb59828b0a720ac3a954d1803a03b4a68585185020b0ac27c487058561360608f74b0974684060d8330181612636f983eb08f26f438658458d4e0a8a98bc2d700760c2cc1a444188824c5ac21c6a7304560d6c1a8424b08303ec011583f80721a9c19893a2a4bf497c17d583d87b60f7c161583b8aa615548a058398d4e43fac1bc761177960d69678cbab067033c2a6983183c24e7ac17c5570aa6464ac16d76123591cb63968644b05719948d65829810e05ccc13c3db07be1dec3c686bd058505ae01e816b01ea0492c0ec0f52c8103060608f84aed70c2c1818424a86b0cb4b5f4ccf838e06a2620c6df2fb130f609e84248c770a0c31d40c181823d5a5e9c96d000250d2060c0c11e9a3dac53cd1fb0aa6596a32fc16b01ea0532060c0c11e85067e06485370a7615a4011832b018a050c0cf463b86825afa27fc341261503067b585530ae625bc4b989c509fe0d845e980c10cc219a43328f891efa15a4300894f0cb63e1c41593aa81830d844e2891b12a634dc01f805f09e6333c196828307160e0c1c387611f0e05cc36f8737018218ec32f82e701060e8411a8b6e8cbf5afc1608f290d3600dc281463b811a2ffc1738235074103064158a79170e30f4621892d018217242f9865f188218ec7be4ccf86c2246c94f839d05ce0a0c1c583411f0e5dac1604bd389fe3dac2a9857312e6333c05f8d37007e017c196828307160e0cb8687612dfa288c5e94ccf897e02fc1b0891b1a6e00fc02f839d05ce021c1c1817289ff3dac2a9857312da017c27984ff199e4c4c8e385691f0e3df436f97d92a123cd2667cf6b0aa615cc4b68d3700be13cc667830b0606020c9c780c91e6a15a42b580971efa60747c34ccf9ed6154c2b9896f007e13f4667832d0506487415e82c10dee5e7a667d29f199e5af636e96bc999f0a0c01f87070d360d0416044ff9ed6154c2b9896f12a6333c28184ff006e1624794817d3035333e01f869b0506609c196870326160c8c162876108e6333ac13c34126161d846435825a71e4c12292d1fb00721a9c19889550a4a4e8ac11c6df27456086328888ab01b00fc185980cb03f0d04b1b581d8bf258cac0dc3f519315c7688e95312345507e0d7941ea9a34bfc0cc53678a9a07841a394d0838b4d9c0e2854d0c0e5c74ad258198a9a073499058178a9a5c12123c4cd0cce091ac0ac1cf0cfe2fa2a84c2832a11604eb19896cb02319cc2a6860103c21892c07c6070c55542622e8341064506160c28173271e5422c06c3f3057923760ab9551035e03bc46e464383d217e4321452d812e17e42969550a64b0d1c22e81cb2c12591c99280acb01724dc47a580981ee071cb2058078cfe599abecc0972fb136963068da4833708940cd8022b00b1af43db82bc833f12ec0cf8224b007599c31288272719599e31496670c4d546e303951ab003017c01f92ccafff12d41e555138576544abfec3db07be0b12a46c051291a4d8abdcc05f2f715fee1fa81d12fed5fe62908a12afef138c24c57f58a66150439257f3840e069ab48c54b0e425a4439357f1a156198c85a57ef81b20dfc10880c49de3155c2a98ef0a6f705d49bd57ed8aa6155477557eb80665fa6ac28572afcf155c2a990e0afcb193432885ecafc70d54b8b57e18a961c7c2a08622af6714bcbd957df8aba57fabdad7b52ec15f7674f8eaf2aa23bd2bedc5552fb317e4495538987ea4e2415f814f2faf0b9c03955eb857e57ac1e083ad0191044e0ab94d5000e044a72ac3071ca95f562fc81e903295f4e3778379064d5f4637783792d415efe1ed83dd092d51ee1f083dd03514f5e2ab90589cb7012415f82c505ce0074b20812b029e162403993d72d2d0a961a482a52f7d374e0ec86072835366630395f899cf0c2c0434bc781ee071c02483d187ea) (q (ReplayFast.packedGroup 6 0x8c5d280ed01f640b484085f92fb606ccc24896b12da2704472856f275618e40c94b6fa29e26ae155818101aa017c060803313560ccc4e8968b116a22bc48d896f13aa15cc2a880c906c20e741738087007e444a4d5c9ab01820aaca59982f0ae625bc4579703225526ae06082ab296660bc0c080d5045a017c0358033051600fc043876106322dbc2b98bbf12de22bc4a9809b2c32140c08687a10d0e26ac0af50e1ab1a5d82155c0c10556450c2a9809321924e5c0d681b1036a4204a77902c9c630cb498590fe9c5b1a6c44c42ab818200cc15583332d162264b2788ad115e1a8c34e858923aa25bca6189d50ae615dc29192f10cc21ff497f89a121c238b471886690c02189c96e81cf27ae42642c58c092eb61f94bb852ff8cc2149c31381cf2129149e33085550aa243748c286690362180496e9191261a41040f1852685570304019981b0556437c8c994c312de22bc4a997032576140c88a90430d36607a155d81b305e030497f978305552ffe04989d5272e25bc457970320e643040da845d2a364082155d82f018200cc04987612f8627549cb8bad0d3625bc45789532e060274b0c832d225606b458c805f007e0a0cbfe82c100460c0c185807f05562ffabc1c0c1303660bc97f803301261d84be189d5272e1a6c4b788af12a65c0c04e9619065a44ac0d6805f007e0a0cbfe82c101060214181830b14462dbc01182ab821a42b415580fb1af25bf297fc0932f864e5cbc1869b303e4bfac2ec6690aed60b61ee83df25f9606e2b580c10132606c1c593130dea00cc856821b30ba0274457896f305a43c2c2ec32d2d41606e060918d09fe5e0e2a9809313aa4e5c4b781b1115e5c0c86052ff836206cc80852918cca4aaa0dfc1bf252121062b097d8842319dc30088408183084497f80c0aaa72544aa956558ad2084c066556fad2611740e08541034d08461088f74a9a31b7c39a41bf801e00440688207037e5e0aa46d44f23254ca63429328a89f00b4b6589d505e251da108c0c125fe08425dec6c117794bfe068834719414bbe3e587c70cb108461088f56a0c7081c9704eb783a6049246ec05920c5084610880c10d023e1446e806500ce4bbc2ab85530aaa3da47b78d2d1a5607641098601108210940b88eb6a5df14947a6802d0ae625c4454896f12a6140c34d948ca0c700b4831807091bb617446e85570aa63dbc2aa85530aa21a047be82132786180497780cd0b7e21041c68d2b02e210940ec8eb789c209ca46ec4f30ae625cc4b689c51d6e4bfca2783610d0234ec69b8f8711ba1b7c9e283870706081c0e186072d823e240b884dd04e5513e75b857312de254cb4b858912da1a0427988dd040e070c9e680cca5ff3adc2b9896f12a65a5c2c488df07164bfa4d9d6131366273297fc56b238e0324a2781e3040e094c97f8f291e6a012409285f929a14bfe79a85f901de066414192fe9d6f15cc4b6895d1d6e3df2831d5ff0a325e4409a986e9d6f4f0c2da95ff1ed5339e234847504f108461088e8097c3126418e849282ff00fc0bf8ce68bdf1f142f7421181820354340818103b209e4273821109fa1b043b38be11779310601b8f2891bb3cd46208f868423017c06080d5030200fc04383030d0213f40ec82710422083401f8d3b1a6e60a2060c0c11d6e418c46e91468e17140c905870a91bb2374872551181ea008a975c7fd0c4d2376b788ef725d6606cab797071b96373c88d901b11ba4c9483648dd82ae00b446e9551035e163447093571152233426484c729aa044cb2a9510b037466cb83911f30365bc4826581b85e2055c03988a711be554499290a0a6af07a49ab9550a5d7606c8d0970730e24baac3dc38b26cd606e77b981b234161e600e9640b0af1b7c2ae892ab0931b7c2ae892cb03755bc98e97073036406aab7c02d23f61a9c19882f112b60a8c455956eb037055cc0d895b115601cc178911cb03747ec88e518983c646229a3c4b7109148de0378071029e0b9c91b45998b3261e2865c5a53035418e7ba8eb78182615cc2493471d6e3b6e2ab91509d6f6124c3d93471d6e13ccb838edb3102431c86590b70dbe47ec4a897d9264a418a76dcedb216e596c8fd4edb8ae6180475b896f12e24a7c4a988a923f65a5c88185890dbe4b2480a81572f2243e22ffc5ff12c93ade75b8edb31063b54bb0896f12a647ecc4258838aae1b7c3009883310b5c1c76058838a9a47ec353895912aa26f44b887050ade1ff4330970eb10300b4c1c97b522994e2e4b7895323f643e4016896f12a6140c4b888a912da257402c968f2f2201c4914c9cd059e05749145347b0f661249c59346b0ff0d843a55347a68e154c8a153478ae625bc4a991fb21fd20664068819268d61f62fc8644b0f761248a758778c461714443547780b2154c016896f12da25c44a9895d11525a5c281968f28ee01c2c24d70730ee1494c2490beb0f303e4a755877b09243c2c33c69b30cd61be4e5924f1399619607a96fcb0935c1cc24852530de2754bb085770cd2153488891192afb0784abe52c9ab4a619419692c8b0eb5544838586fb0de6124b8398750a4a5bc480f587592de254cb4b858912e222a446f852502ae5e44c0891112aa24c948355849ae0e61bcc3b98492ec261d48c38553305760ac2b8584982ae1a6445389532d2e1624c245877805a) (ReplayFast.packedGroup 6 0x31429b828326fa0e1c0118ba501f646648d186df2096427cbec81b328a90546a59800a823706c4b3f92dc801701d400590e4822b0f6c094400b80160304019930d2d1622cc47988b5138a26f4456833300ea026404984f3032205f408a81e303d2427c8be8e431c7e390471e904b0ab606d408d91a30dbe538cc2b85f70d461a742fa899702b1046e02f856b238e0e340c24115a61a002c0c8817d018200ccb4588b311e622c44aa88ad23aa01d408d830b0229046e0be814f0c5e00ccb4588b311e622c446688b5137a22b4199809309e60a2c0f691a3135245f47208e3d2096538cc2b85f7036a0544351869d0bea228c121811b123a13241f341ed82fa00ccb4588b311e622c44aa88ad23aa07b408ac5050b12045482541ed8ad600fc0be814f00665a2c45888cd115a475404c869b1c8638fc82581b52aa2054484f811b030a0f8c1819850832318bc06080332d1622cc47988b5138a26f4456833300ea024c279821d23465c744d4917d1c8638fc7208e3d0dbe538cc2b85f72c4e5f64351869d0bea427c4cb88a313d60644982904b036a0564123880282b307cc0f6863f0c661cdc1b288f509920564124419183c6085c10c976b03210876060805f00ea266c10e937893370304263c0332d1622c44aa80750a060c2e353911c843b00ccb4588b112aa140c0f180332d1622b48ea8e431c7e0644181830b271e427c0d897d508a24da20c8c69b00665a2c45889552c3216240a8984b209505462c480332d1622cc47988ad23aa04560da9551213e091cc0a91a480170304986806b00ea0264005917d233215a49898361022a0e2c8d1411580665a2c45a89c5123626f419986df0aba54c439b96272e160e7c39a839d2e6e1b34b8d82fa80170304019930d2d1622cc47988b1119a22b48ea88b5137a01d40f1800b029e05f48cc904b043606d484f82450486507c07785fd099a14ac08a866b1336589c4c891cc801703049868075001600ccb4588b5137a0ccc8d18e43233238fcb8e94e3043a087c01f869b2ed64b5a005c1e3018200ccb4588b112aa22b48ea88b511fe0ccc03a815105ce064472191991c7e390471e821d0436087c84f976b03624474353956311fa0aa4005827d0f4a54140c9419185ce078c019968b115a475419981b51c86466471f821d0436087c84f976b01de44740c886a708a223f413d957282a30304019968b1162255403a84f302a24664825821b213e06c48fd89ed028a44742c4869b309505460f180332d1622b48ea917d2332086c84f9785283e17ec2fe86731c7a39048cc81b50e5600ccb4588b311e622b44ae88b512360ccc27989ed028a163434e8997114627e44d78985133627ac0a884c7099a20d48d288030cd6208441d8ce282a3090c0a885b90746273428a538993be424a986c075234117de37385f712554bfe17186d8a5e3181c0d552dd8362543a88ac8af21bf25bcbb04edb8f5e1b124f7c8332cca19ba48cc9192d1526862ab94d08d3305f486545ff8bfa17eca8140f181e203bc2ff42ab9272115203ac0c100ea453c34c8edb018201d44d0914f055600cc2b9896f115e254c9f3850330721a6c4f789ab1c6306cc840469993a238c434c4ef193a2024c279855313ae5f0c4ea86a31de21bfc4b7896d12e25864496895d115215ec48442ab855601d476b50c18aae5faa85bd58513a93bc64a8895b12ba22acbc791e52f2210dc14b94fc9a1b25bc4b8946728ed268606082ab00ea268476d80c100ea453c4e880330ae625bc45789530136140c34d8d0d036a4322686d0ff13df607c8164909ad925e3cbc88437059e043417b859112fe2422485c553121526868a7872b13a2268476090b721f227542a9938a93435c0434cc033013a22bc4b789d5228501d6060869900665a2c457896f0aee0cccb27857325e21ff4330858900ea149e0ec862680eb030434c80332d1622bc4b785770666593c2b992f10ffa19844ea94c30b120aac04c80eb0a4e15442918ef113425f9c300862725ba073c822909928da01d44f4452780665a2c457896f0aee15cc97889d5115a475427e87fd0cc2155429091850a4e2eb484a8601043627ba34cc0c105561a646864e47865e4452686cd0d1e092ffe82b81b32159239637c83248d331a6406082ab11ca60bc11680330ae625bc4b888af12a622a404e809b2c32140c19685890d362ffca468e472712410c0d989ab212d391e2b9896f12a6586401985030f4222bc04d8971115225b44ae96c92fbe5e4417a8135021a05844bc961297ff607c75281b31d6626ae103956e91cb03041558f052e021cac1458033013a593c45688b112ba22a44aa85030f4261cc8c6469981820aac47289ab305e00cc34c97030136445486081b117fd3436895946b231926ae39586992e063b2ca2791148d3322d445888af123622a44b789d50aee3bbc86f91150d320904b7d48e5855623944d54b6f8b4a2f1a4d5c0c1013203ac27e87610a422eb2472c2ab0182026407593910e5646342a980330126513c9cb89d51a16343475f81b1036a25bc7598ea512a60124723982485572dbc4d582ab01aa239497f84fd0d8260e4c1b52ffa9660aaa472cb6f13560aac0608df31bea060402f80d502fe52cc01f8087060652dcc1d809309e64ae498180c50a6e0d848a19151229a1b7c141838726fa))) (q (ReplayFast.packedGroup 6 0x558c2c483ef0e195156c2388b4a7db00640098088a7c3579488e4e6585121bdc72ac47306511bfe18496d487df1ff4c1c43cf8dfe0fbca2a80332bca39541a684e305160e4c37d875d079e399477b8e411c7a5eec8d14e558dfe57941a683ef2c6e515437d80331fee3e647fa86df30461a6c0ec8e5527c257f4b3292caa5d300649f648eb8d02060407092e887df0fbcb1b86ff28aa5824af284e3065a08b41c986fb0eba0f3c475587193ee026ac28cd091a0e1092475c28b0066468c8258e411c7a3bdc2b289f7013623ac0d983612a12427ab04d5e509c60cb414586fb0066024c279965d1cd21d744b7896d079e22bc4a98f071d46026c2809633035a06cc2c485f31d621a04b048624accb1ff4af284e32fee1254925845d0eba61c460c885d18450fbe271832d2c6e1bfc01984f31f3257947fa86df2cca140c4ac895112ae26f446787050ffa07645fd97f708ba0f8c1f78fa727c203bc42081191fd6162433b8526accb1bfc141832d0d365cfcb328fe4b03b0c041ba83c4a7c30a0cbc68d571aaa06b40d98fa72a12181cb6093e0accb3a4c37f95e52c6e3e646ab8d5500665c044b78971115e254c45493e70a02043403982e730a158de37f96651c5a0d34b1b56658dfe579401986ff303a5994281895512e225644de832d03a20fd4bfb87fd2cba468cc3cc6df0e0959961969664b03b607437f587383a60562c0ecd551aae0a0c31d81d107ea5e34183830102d2607421240b180a65364971814f05ce09bc05883c4ab43014cad046ff8dfe5c72bd3c7c70e951bfebd388990dfe0c2abd3c6ff066a44720b7d5f90a7a05ba37fc033012613cc2ac89d10c3a5e0cb2e896f12da22bc4a9809b0a0614040d686ff0b1224ac2f997a6b0e33e940d98f96b0df024cc2fd8132985614634081d9050600cc28185010d36162415f983908e6602429a86f73005606e1fa981ab01f5794c0748eb8066024c2798bd9275222ec45789530136140c28086a30d3a1bfc086892d1ad235b42bd95050b2206dc4758980b097254c4b689710a0647644549694b077229c45d9610b0731a04293583787b60f74247582f8ab25974acc80b6b04b0cec1e2581bb0f25afac04c33906514e1e97a938729b15eee4fb92f4af3b0d34bdd54a98d3652a2b8dc7c50f8e223ab3fc30b27461b7c8d15455a8aa0384341979ca8ab5c6ca2a967eab131b7cac4567f9dee0c2c019911d066a4bd445889552cfe1412bedc3351d915156bed971b28aa1d64c04533d8416070422e933cb01f159431d9058b0130a2c1c980331c7a3bdc72091a313ee602404e49f78aca014c45688b123b222a405991eb13ee01baa2ad7db2e365152ac3c0332b0d5f9ebf38278a8ab5154c04c32d09da13cc5f588210b125fec5fd89ed20961174bf9c1b3213d515627680331dee4bd402988ad11624764454807105ce57948d1856528aa47aabf3c13d04e95f6eb8d8fe4af0b00ccbc1c09d2efb22bcbbdc96f2cb95c6eb8d80332cba25bc4a996d69cd300cc2ac965d2f2a25bc4b9896d12e2254c4e291d91152140cb0886ff26d239a2bb8c3610181399604e88b1115222b48ec85591d6e39947838e6900a64ea4059977b00e15c6eb8d971d93a23ef2b8dc0332bca5b5c4aa89712e03530c7fa56d78a0259fe2c48beaaccb1a6cb1b55fd80663adc7fa55859be206aaa98c58929fb57f42b9521f82ea487aa77d1d7280d534619d83caa91b590c1b083c705ce5b32a10c1e3284151de13d832a8163078c1b080b0a8cf078c13949f7826612ac1b589f6a8ab0d84a2a490b8066242aa2ac339078d507e457895313854e2e31192758b4649d29b8c1b103d2091a9b4c7bf0f821cca98bc607039e18a2989c3f530114c360e4980ea5f70cac99d9370a5bb06cc04d52378aae596a75bc5572fd104b6004812c97d306cc4209454974b0bc4bbe97029337366484f497d81ea04aa4b2c05f01aa05fca5a492f83be189a47ac8af013606c46cc9072918b072497d489585ce0f8c15f44c983be2fa21c3c5f7114501d64be815d120e0bda005c0750016451a0acc6810b4a189a005c075001645f2060c2830682076419285350c51002e0058159045a0304019930d2d1622c445488ad00ea0e1c199956900b2479444c964f00de0bd434d86a30992040c44a855d303e448244ac95d2bfe18fe2bc813502c30584469851ba4da1642264d30d01820ccc00588990d3a1a8c019968b116222a48f282ed2c9e55a44568075070e13cc264968b116222a402c806f115a257445a89bd01261b7cc2b96272dae5f7c2bd87e30f8204d428d81ed112635a4a82889512c9146e1eb892e89930304b27803300b201bc4ae8075012613cc82781ed0b16054c13f88c5131226bc367851a898f074c313438d85a209fa0a8c15120950e1e27f80c1098e4c321b2c1790d02074c313827308fe049a124c1c30c0e5fca121c0f50b81002e00580751ded08760bc85a51d6d07ce241827283db617c0374159818201d4986833302b20646185889882b34c3403a800b02b106162ad97d882b30304019968b116222a419988992c9e45f477b81510d36162402c904b07ea48da0a8d17d21ca564c77b400ba61a002c03a80c102a206147218e3f02b1061603a930d02a24c5a0acd4b713520ccc0c080d500be00cc279803f02fe021c18192b92606) (q (ReplayFast.packedGroup 6 0x25540da89711f2e530c7ce50099cea044c18580331f62439437f869b2f593feea8492e103c60d8405b4fab822639d4778c3090c7539d619a8e751de23ef488e901f036a39a2778c335065a0c2c85d8fab201239a40d681b320c2181c970845d03c606a400e83231cef0d84c174e75866a0c2c7de90bf223a39a40d88d9920e139a60198cc9aefa026a652c5030a021a6c6524cb1839e57da652c58900920d341fa81df30c132260d881b51d62366475149a1867626822c0c5812a05321e22e96a106461504b67497dabca43ca4a4c13529f5242e1bd92fc912b542480244419f4e36647cc41138882044c77b430186f25422089c441061600cc87289d1223a0c0444c809d0d3622c445488cd0672607c82581b502ae044a28dc2e72f390c06220830b21ca274488e8e3f07261bec019832d27c2468c28d8fe506f24f6437b830102a1146e71e8e4100a661c4a3681b11336412a220c441112a146c0198eb72bca3c1a44ac44113a23b2228dc30b006613ccbed80931d7a579478386df0aae15cc4b788af125a026c95d85f303623a8cafc8eb08883110444a88990d36430418595e5067243cc28d981f20b12256019809d0726430448589d12225137e41d84de8e674f7c11b8d4889bf0dec98f444189be110228dc033036a055c95d814511621a6c45488cd022701cc44a811289bf0cb426f89492bca146c1c987331de2463a180c28309fa0124c0f83f50c761a6c90886bd06020c1c0a287752dfa06b44be4949abca0cb426f851b13a239a40198c872e02607c4a4896e8a370c2caf2803321e6530ca84896f20ca22bc4a993e70a0606cc34d981f201d137e18583612c86137c1b096432bca0de428d8c879f325ca4b80451b86f257941b096430066607c1fa863b0d360ea4281814512aa06b44b88499298661744108ffa89bf0de47d84441991232940578c87065a0e4c22084df1962146cb50845d028a15040d681a6888332940578c87065a0e4c22096a108ba150437a83230a3600740a281ad0351137e9c98019238d110665280af190e0cb44e883930066078c658856b0dea4e4c220988f064e008414384511992140c0a297b512aa06c44b8906f30ba547483b84df0eb2208433a93f0999359948389319036217ccb3e93e699632744019851b0a0605144aa81b112e2530c83a451b8a3658da652cc8700665c7464ec3cf2cb932264e883612c860de47de4c8793a20c2c85f4c8392aa525a5fec1b120d92686afc85412d41242634d97c28e6702bc1c9851a8da31a6c9b1451b93a200cc279986f298625bc4b68971115e254c4ae88a927ce140c28086a30af62424019809309e661bca61896f12e625b44b888af12a6271445493e72576140c28081b10d4615ec39980570a361b42399c07100de05542c8897724da03cc36882cb11251b462ab86df135e243c36889a10e6612b41b7494992a6525a1e7c55912de25b44b888af23b222a49f393df045e5362185c3cf01b20c2c02f94ab079e0364c41894909da53444a48c83079e0364185805f3106031410697b90a765fbcc478c8705ce0ed45fe832504f66112643c4ed01b260924a4cc83079e0364185805f3106031410381e3130652dc64380332daa2524c4485031cea46cc85a89512d8a17e48ea937b28de417a641c3cf01b20c2c02f9883018a0834bdc853b2fde260c37d832d066a623c5fe988718c70f14276875c97fb376c92d49499bc6610c73b44e9840e06aa185c3cf061603641c084e909da1d64a6844e9861657941e78c870616611c06c838109fa14849c893b70e5602bc11683930df600cc36096d50a06320c64e895b116e02844a484e9079a32c418a844b087e113424f842717fa329466484d70f32042c921494987260ed41dc8c63129232c2185c30b23460f3c06c98832a5a26a4af597ea9293127c166843106e6252426b4c7f92ba57fa274c4ed09d239bc73892b886170f3c06c9883006657ac36f8c87045a0e4c27e988b0a4213b4185834d09d60f2c63f8c7b0632127c26a8c852746251c39886a313ba322c4378c89086a1f42185c0330dbe0c2c9d1588f87ba0f7c195588ba1824692185c0331d6e0c2ac44c6df2daa4e8aaf5d889079e0364c41832d09fa54b437d828327b25eecbc6832309c614ec37b8301060e0f7442583cb17361d743ba87c50d7a57ac2398683111562261e780d93106321c1968335006644747649113225e139cc4496cab1070de41e7567f86760c92643d88b31060f3c6438983288659fa643d8833116321caf28190990f620cc45967f109a1bec3ae84fd0a420d34643567f806659fac46c3790795620e1e780333116620ca5b898313525fa2c41d88b311a579486083cf3106399cad791aeb11b622c1e780d9311a0e04a96889931061a9c892588d8df613f4360988b218221343ae9637198f1484663588b909a0f3c37d832d3116260c3ae80d92c35622e196884d079e036437d84fd0a422eb4c11d8230eb9622617383c4ab5f0364a96837f0cf6084c977959d00ce15a40b88b9b09d256bac43c32d01b20de41e458798a06482cc3c44eb89c613aac42c0d906f254b2c41c5552fd55eee06c97bab103198c2b75847865a608e973801927255eee271837907895b56353912eab0f561c38656658d4e1872b1bc6a7225958262b1892aabfb0cec9c943ef8d4e) (ReplayFast.packedGroup 6 0x892808d01121e200cc0da80a1115e25bcc1591a0a0234134808929120a9546602f80d7018a0cfcbe997650976004cafd462d8cca18b2a4bc8152dfd4d062ce80f9024904861fa81209ba7077c6e94e698a964d02090c0490241374e2798e68993b074441481589913014ca6a4bffaaf206a25ecc4870251161e2ca85868243140c280869b0b126182082c5a50991018e0908bff020a018c4758bd92a3243940da81450d36525a5ecc0331912412a090c063020a2ffc6e982a5032200cc1c98c9d2ace3bdc8728121036a2f62ab3c0330ab25e0cb2e896f12da25c4457895323b222a495d85031d7a36dcb4a4c9d9d46403c64e904a9ba706441c995190a963bdc825812117b206cc4148dd3213d54660198c89af065974196896f115e026c0d68c8897ff018c7cc8bff1f6206d408284f3257627b4457858912de3f94bb08feb0c0256f4a68cfdf29a23fdaa6ec5030a0252ae34d85892d212ffe7f280631f3204142a5803306aa20a40ec8d050d3605140d98681262e3e9a082c06303223fcc0c891a10322415c1c981051e0a5dec084c191115e4aec47590f0820b415c2ac8e611cba00ccbc294ab17b20cb42b88bff020a19843038108a9a319a4a5cc5530ae10b2e07f81a8824300cc279809d2c9e22c409087a1013a22c445488ad01260b2a5ecc03309e62f62a55c033309625ba9c3c45d2da10b2e9c380532c9210dc0f6828f05952f660a289ed013622c445488ad0f42024c029951929b207b414b94aa82130424280410580a600cc279809312b6254c455983b29b2592414681051135042602981ad006613cc0498589021a042431294d917b214d44538361001a09ec19254ab82b60b2aa54c953021a14029acc60703b211745fd81a9102a209c00e80ff26b20ca28d9c6692321018e0318033295246cca4bc6ef067e4c7aa33c355216939de21b8053275202cc1668e76a75f152ca70862b102253729d2c60103a65e6a9b2c1e91f494ab62a0862aa487155c7f751b380c606448d99785234148ee1da83ad064946ce0c88ff285970b2c345898e9cef04cc255923a99930a1c19544418ac65682137c289027a52e2031c44100c600cc1378cc91cee071c84f94e722f939de664832d09e6266c734c9ed028a162434d90b49993077c734426f832200cc8d0855903be366485681b1013622bcb15896f1042352433491b6816311cc0954063888202c401e832d032209bc8d08e3f1c8643940e880e102ea138c13c8cc91cee0f2c1bb80629cef03840e8817509c609e401e83ad27f6018e92d80630baa05aa664c175007a4e942ea808e84df09bc01981ad199109be1378e69865a3226a6280330a06146e34d8d0484df00f419681910066398c72f90f103a203840ba84e304de09e43308d4912de254c280858902d6049492d801d2f1909be070817509c609bc1e281e31ced110619681030322110405896311f6105a69568502816302c49218c891dee05a473481452a321a6c28d4e69835a06c49b2909e82d344740b4899b8362266a644ce6923663222921c0b1065a040c0c884419fe61bbc22093a3028911060d88440a367156401983cf02de15c272dc1b11b3242820b7c233047a56820b4d243028902c6196803301620a2c1fa81691f62439475e8db71b661564c1d88af12a6026c28181ad0d36396a0b4c3f5065a06440e897fb10520a2c19680331e0a397473091a11fe6396c2ac869b2ace60ea058c03302d205bc8d98503028a25544b880b12cba4392058c95b115625448ec81ad065a00cc27194c501623bda8d9d1b321ca3af485f8297275d05be7d884e3244105a60c8803309e6026404980e303a2138c0b491b30a0605144a8895b12aa4764455897128ce5314721911d1dee05bc0299649213e0a34449818b1052152c05992af0ac64662a33cf052342014ca6c85591a9202cc0a7866128cd46cea4b91b29a0b20a42a5931f216a15042c48d052f95525e34d93e1865a5e629d7c0332d9946ce0c8803309e6024c7828e63234244ac2ac8291052e54640b791b3215905a604c80e3065a06440198ff31fca355c37797e30eae05a47fa53a38d364c7e414854b0e4d490e14b951882d3074427198370766530c193832512de1164143828912a605a290bc36105ce0f1a860d1d9275105a60b485010b1243028ffc5650bf207e4b0f51b380a630c4038818b2f89430609383f9306e4e348d984950c56117c29a878f21820c928d9c12707f22054239878f0646430607c8013024942d64149690a0ef07c4ab04e758d9261fa716d6291bda55848ee82d32506493cbab411587c204520c8c4fd0df6044c0c8834d027638b20c8ce750322044c71689831cea00cc4e88eb7225941d60e781a908ee116a7fdc1b5014138b67fd81131cea38b437f5061838e485a7fdce75006627447de9783223939d608986fb09fa0cb473a813b1ff5417e06b96dea0130f6c1ef82bc8277035c09d4ffb822639d419a832d061647a41bc85510a765a84049911d217e41c40d8939682770c2431d813a9f57078cab04f9d8dea47fa09dc309007e1bfc141978d2e1a0af41ed83f70d7a1dfc3c584fb0d26501c9d780232d2604ea73ace751f5640247ce8113061200cc37f869b0a0605144a881b50362476482f980f1ff6400a82fc0332f593e7608980332bca1bfc34d8503028a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dd24c1c3790203181c0e7938681af040418480d7033f0ce4bdd417ba94a4c7a06bc101007e017c06b83790506067a084c02f1ff504060808109130639aa084c10902f615be020851f2f0d05ee9fa81011a7605ec080856f1cb105ee0808ddb0c5e035c02f8101083a108c1bc80c5044a05ec08091d708ba4a028ebc0311cc6092619a8eb682f7390c08041098202042470741018212017c4c1817b02020b94709410181ae017c12490e10492040412480d700be01041bc819f0512147c92d424982f604244c1917282f7042402f817b05ca37e402f82e5049200f4966853723d10b9627b804125990926084805f01ae370c6b082491a4e00ec96795328493042470082490ade381a124c4f50212475c6c583dd05ca09246d351d787ba475c9408e10a3af00d436f833517d10b9688a92ba82f74fd417291d702f54a0619f97d2a4b747a429783790a1a142ca8c9412a3af00f402f80d72fde05d4993937b277e496cb62945b0752197c2e4827682f70b9402f80d702f6438628f928082f704247af82e500be035c1bc80c5007a067c143817b23d215a4084929122d2434c884908b00622e560d890e082f7035c0bd462d830a25b2172c62d00be035c8f483790a765b145ca9440841b078c9f1410181ae010427b805f2fde260c1bc80c52d8a0834103808723ae0a1c01182e502021e2c369538f8d4a1a7ca81462da7ea18b2952c6690ae918b69de862ca52304248b052378a7614bca4e462d821245842b785571ebe40d4869862d22d1417e5518299155d2eae14c92588547027495296a28433138c808421782763c8401a8f46827700c4017901682130424a91813a833726e4a71413ba7ea085a084c2190276066c4c181091f0d08665d5819b0212260c9fa8f4e83374fd40cd9443042f2eac91b419ba7ea066a09dc2a309fa0d3c09d419b82123dd41bc8bab0212017c06b80c90a76066c9ec8f1e8337017c151905f2522035c0648537259a15a40628bab02124e3c10c821703360c24691925a8337022c04385dd0bc614dc27e93cd259a3d3469d819b30514e3e2ab86df09e63df47a1852d1e694a465d5803f246f04247a651df8a764f625d5d3f5175535e66bc8d7708492eae4c1810917563e1a82fc2a302123e125d5c1091eea042415188e19f0a218e91b91fa8d2b00e4c21456f8ad247a2151c2a30ade0424aa383790dde623c69d96c48adf035c02f82a32882004c2a8c37928fd0dfe27d85310a7e1c94bde8722861b00fc80442a3854647a2182c8df13261912151d54702121a5482f82a306123d32151c4fd0d2a417c182830d00be14dc01e92cd2a8e15a42a882a3065a042406b898305160dfc3ad83ad018a3dd40f1856f12da259c7a18d3b1f0e3df47c48665271e20b4c3e8f3486ff417c182830d00be14dc01e92cd01ae23841bf97ff01891a5608495471eea1a544318305061a0424aa385690aa2017c06b875b075a15bc062896f11be34dc69d91df271e3cd234ac86306120a8c19684fd289a5ecc3d786c30d2a2eaa431c3790212551c2b4898301ae0a8c19683c90eb60f142628863287a3d32431c8631ee93606295864490c700e42a8856f12de25cc4a989690a063d0c7c38f7d1f121a6c332882d1b021ff44314f4192aa1412151d43d2a8e04247a6837928fe017c06b80c5067e5f4c009827b23d215a437797d10976089409e808705ce4e8c151456f8ade3d04bb086691f053d067a298811e81477e7be8f292aa23d0a084c8eb021143b614392faa0230de4c124c8583be53b25d7c8290a962eba641c033115e254c04d85030a0206b4a554c7b8a9654825d7c45b0baa4c5a5d4c81d2361238629b944d2f661ebc361877f0d2a5444212431991b212420a3c13d0449042618c819109fa017c06b91e906f214bc29d8569018a4f64c478147065a2eac193801d00260a1c1448451175e0c34042810920222ea447091a11cc646b49c79761190a42b25d4c379065a0c9c0c8832d21e2238663d87268213035c02f837923d214ec2b480c5028e0cb45d58013050e2ebc186832708a2623c0848c8311c215a45d48d7520a64e3cbb09005190b25bc0d888df2fa923860f18033201e43b464285f911c251ba641c32d00664394721919920964e3c0da909f2faa238698f8c8311c104260c891a121e246b482b9761021225ba5d7c32d064e12ec043813d2521051e8f4853b06f2017c06b80c50ad215445d7830d060a0de4c4780332fd2051a808c6c30f6e1ed4b224c7b88e611e40914147832200cc8d090e51c86466419f97d3271e427c22881b1028e5f525d7d05f06f247a429d988f00be035c06285690aa20644808833f2fa651fc25d8013050e021c0b98db91aea2ea47214baba3d20de49ce431986320de48f4853b2f0e2e56009967e86330de406b805f032213f44c192812ace57ac1868319172a31ea5d4c55117330c8495d4b95865a035c02f80c90ad214ec8ef89832fa6623ca8c884b0eea1dfc3e283fb0d862e545d58bb1175e2e645d482d30e621e5414e947498f7260caf5831918f6559a642cdb91b6a4e3c8324c7b81ae017c06485690a76260c19f97d3311e546463d8c851096322c3988e6aabd7559c02f80d70116004ca3f531790524c5aab3c05f01ae4a0406485690a761544062819120220cb41928327002612ecb119291ad42) (q (ReplayFast.packedGroup 6 0x5425fec07521c9242603a8f42870f01d41c38f4321a6064487890d312122436013928091eb009c75b438780ea3cfc867819121ce50f403a8387217501d69fa88f500ea0a8c06b890d1ba62ff46848d070c5a3c125fec09309ea530c4b7929f309217cc553c6df0b5e4f942a2869b0e0a1ff44bdc1df0c55243603a91d691eb01d406b88f51dc615747408093121a0644019832d1e0a5f0c9cb869b035a3412486c55d2fd63b8a47ac07501ae39fc9d191e880eb4fd403a46cd8dbe5a6203ac2a30d9a01d447a890d00964af44eb81ad036230443168baf1b39250645481ad02a1243602584f5257a16bc9f285450d36275c0d681b1121a42b4303957126a1243636f94c330de25bc2f9929f2d1a18aa47ac075054623d469b8d3b0c59240e2b4933491eb01d436682a3009616bc9f285450d36077c6088f850dbe530c4b7929f1a761c141bc815d0ffa4ab203ac6cd00ea0a8c47a8f5f0b4a152c4eb81b12f42422a47acf5f22e2077c01394c31d6e25c44eb832d066a22a40d881511b3241a2396c14f26a11b3603a82a30d9a1cb419f8e430d551cb6a1e93be8d9b0a8c7ba86cd234215142d781df012613d419d8d990e5a615c2f9909f0c4a17e433991988e5b009c45688a5013a026c0a8833517f91b3603a91608d57077c41497bf0c5b151c27b81df10524af42d793e50e260cde29c862a82a3009c1fa804900b2479403782e7029e4a34b5f40f387ea077c95e85af27ca151409386b30bc6600a03ad3f5005a0a8c081839302a201d437d80f3264e5274ad8833712a62434b4b850312f625043d086ab0ee21642079c075194a03ca03acca5005a035c03a9327022623d4ad840758206157427a839303be01d469e8d3f06f236642d28f3702ba1b7429a86f73006198433985710c5a3dfa0aec33b2cfe0c9c00e8013050e1164095812507e253da0a8c4fd054632940a884fd01ae044ca768355005a0164151855d0726077c4148c8329ba229c4af895b25c601bcb4788b702ba1b3404e8387120503ce2ae80d71e9a596c01684fd00b2040c2ae84f52d2e140c3d0857312da25c44ae896711525e3cbef979100e215e4b098155051e0a5c4bb94fb0cca03cc42085f903d21cb2079c10301e6224c290833f154d01d6431802d29865b2c4b7896d12e2254c4ae88a92d2e140cbc780752fbd53b61c3911e82a305447a54ca5805a32944ad88ab295700b402c806f029e432a99ac6010ce64bb4300854b0b4a1664a97882326695276016809d115e56c2a2dc05928872754aca94d4a8271624ad553bf870e441a8f4c0d7070e3b12151d3f5054647a47ba458781fe161a8f4c2a323d2475a9d1cedf032250f477c51e9854647a4872473f8a7619cc2de873e9e833d04458539d9152573203ad7910f421b3403a9612a4b71d6c92d52918eb64e72802c8291905238608697908547035c15188e125223a02470c2a31e85146e2a293d1009a520c34d86b30e0a4e34add42a38546035c28d88e113aa25bc45792bb1d452386ac989d7036222561bc88948a37035c75e8027201e3adc4eb832d03660de408090648547035c15188e10a36406c85d8ec52b263d2a28dcf4d01ae044c85f90050a363b22802cecb2b26408228dc0332b6222bc4a993e7013a140c0d6832d0a35238615184fd070e0a8c80293a311c2035c2ae8e811e520164a6a88a71152152c4a989712d2e4a94bb085891f1256447be53a3a00a3d0a9cec67f103a152cbf085b30e3d40161519005264e035c049855d1d4606d49cb5327812600e427a80592b2656c44578953013a50dcb4b8503114a22a4354829112ba25c444997df2ec204de09b94faa00b0a8c06b90051d794aae2a59316a00b035c089803909fa1484878900512130cb43778909263d40162ae964f013a4aac2c486612d39266e4b7857085470a8c06b8ec91e9a42fcac9901e85470a8c4cd9005264e3d0c196802b00b213d4049833521e2403c2a897d104f641940d980ef2a294c9e8028f4300564a02802c02b264e4a4419683352b26415cbe890050362275a9c3c5a10cfe1d6c40e95bd2fc24dee3019792a64f4a04948c059298625c445494d51e514a062ae97e8a4b72074390499ba1ca266c7ba4ffb86f20cec22e8322860b07a4aa885f90609266e4cd82a3209616842a280930056016427a81b51ff60d54414845b2a5e427c8cc80ef0bf20de4377940c9ff73fec19a91a09ff706d40158059014222c445494d49d7f1bbca4a42a381ae0a8c7404e45aa02163a151c99b23ae0a8c06b8e451d79396e22892809c9315a4a934e458062151c06b88290b4254bc22d8eff172a3ac26e9c0d71d010a8e06b82a31d0127b6a9794eb292d0a8e2a2855d01ae16841518ea51d7e4aec45688af23aa25bc9528f0d302a2084759952f30c50a8e2d08031012615142ae84f50dbe0cd44f681ad2b72198415149ed8b4200c404985450dbe0cd496580a10ffa22b4b1985f30c46198475e8d531d45266e4cd8f5f21a6564c81a499b81ae3b8a1c3d3f502a305448b08ffb23ae0e1c7ba90e506aa266c6e9438780b2040c01c855d09ea439c7228e491eee024c72d814513da54f435486a1115a22c44ae88a92fbe01bc2bc961302aa25dc1c394fa82a3475c06b925b02a23cfa92dcf7523d3564c82551d781ae3bda6d2c21b1b493fee8b093f50322) (ReplayFast.packedGroup 6 0x355405b8361120a01e41ef83dd06d2333c19992fd311e36f436e85350a8233cc04e962500021e0c6d14cf38ab2024c45a88af137a25bc38485750ffa19843148623035a16849cb8e12999f0f7c1ee92fd1ce530de4b7896d115e47649874bc7ab960004bc140b79b6a01e41c98a69065a2f1c6aa8559186e4c3c05b88b5115e246c4b7839f047215d261bc8bb11824764457891b12da027c1cf823f0ae92f1e0898413082e347c68b8559186e02dc8ec896d0aea2f1c68c4c379a2e07946674bc7978e0882614c56b238e4c440654bcf865a0d62482c34906b30f7c1ee96168227044c03c839306b200ec02f80cf259e5b921acc34714d1044e1a38079072629a4089807907260d64482800b1b8633d4178802b2d9637e21acc04500f20e4c20a840907be0f6c1ac8b85862e0af2482c07907260f3c1a3890500be29a620a841307be0f7419183290dea0e42482c3cf07be0f749028323017a03a208ac78d0ef60f7c1ed834f008a480c35e82c480f337cc08a8db51a0e01e21e7c4f7008e4b3203cc0791aa901ee8ed953c80f3343c1e781e5036201e419697330826105c0c482210132018c03d94e7004a00c4482830d277a370a482c415082e038c0348cf280f701ec67b42a792de582c4b6407ba77a37e203ccd0f079e06c404f89050ab2079445691d90166000402880092ac222c44aa960d11fe104c20b8189044229a40208a6900f201ec5bc83b5170d01e63c6877b14d200fc36283db00f22dec5c282a716ed01e63c6877b14d200fc36283db00f230e461b8c29054f0a646e3407994d201e401f803d07762f3c6e38e2b1c1635cc3539563021e0a9a534c3df07c229a467983bb14f6008a679ca03259929a653492cc920b0f3c0f28d0f036222b48ec95612e6633da1e7cd0f1ace0f3c02e8d9b0f0715645b581ad013e22b48ec80b303c635c21e7cd6700ba343c2ac83df07ba0cb40b783cf1b3e342c5b5830d035a3774191803106c246f404d43cf865a0cd41e7830d1a86360a1e7c415082610241ef8783082e0f741f08069032233cc67a8323009a13dc482416f8ab2009c1e7977d0ae205bc9f34d7187ba0f849784d679b1e350e0e78b6a9a7b0d4c32e4d0f9a6e343c69e8b6b1b3534f60e58d9a9a671534a9a4d0f9a1e34ae1ef83dd07b64ec40f08353091e0ebc1914d1d92da5a8a485c3df07ba242a68cd1d912da19a43328d431a66253ca618d409a1f104c20b8189044207942ac83df07ba0cec9c98323065235041b0853b0dba150405b88c123b227144b687370aea5d8441586610cb634ca683c9c31be5333e0f183dd07c2345c68e81f1035618346994b6b8826105c1ee83e1034655e4a3d49c387be0f7419f9616861b0c241864115822a36d20bbc8af12a622aca1b41159be605dc5b589c31b3a333c08a84f700964b340288d0307be01d46838d409a07012c1ed83e1004e16a4094812b029e06b4a32411589ee012c966805107ba34ac70f80271b4a363c0d893e7116222a4037814f0b520452667ce251a06016466794431a31333e2a980d72b2635c42a285a10ce61804a978625035a333c41086691af9340e06b8d0319d233bc67b81b50aa633e43348d130a8a1684686c8212a5d270e5b581771be6035c69e8d671a1a270c67481911a1e342a686c3dd07c234ac70f86012cda34324e1cd37082a104c20484170322564c6b88d790a9618044e14d6799ea349c6b095931bf135960c88d369a7b2dac0bb8df301ae0f74a8d8d3d19ea381c6938d8b0c0206c49f388ad115e25744b78df901ae33d403a855300b2145c70985710b6a198433494271c2934f61ee951b1a6e343606b81911a1e34f24e1c0750aa656c445789531a1a270c33085709a7b38ac6858d9f0362545cad84d0f87be15425b5d3f51be505de6f98413082e18bc6b382251a7a034c0bb920916d607a46d180751b1d2dae68780d70812105c0c38b6b02ae359269ecd9b1a7a367668783df1a0f0f746834d3d87be0f7469e8d7b836244549f34d0f81ae343c03a8cf69acb35ec03a8d649acf37cc1ef8ffa9a7f0e042b586e90eae1d3269ecd2b00ea3504683c38125f9341620a84130812105cc284cf9805e57ca667ccef1a324a9c9f34ca5839a260a5fec05f05c92f1e0e78982973301440114aa78f3e5d6a4c1c60728f5044e0f0882906be5efa079c2a302262ff40798f6b0a36155c300857313722a9a28dc19122b103ce5fe8113054603cc7b544618b522f1a079c0d701e633dc67c8eeb2ec225bc457929f2b863b0c23093e527a21acc9c68aa688c3035c07981911db903ce23080270aae1b7c2d793e50a8a1a6c2b9824912de22bc94f93e70e0a06c43fe930d20d636446c780f288c3064401391572ec22e544b79085115e02741968982860303dc2308cce82270a8c06b8bfd02263a745cc8e7c82270a8c0898bfd1ed60c0436f8b991ace359401385450c021684339952f26461ff40d692cb27ce0cd445a9019137a146a5ccc55717310c066528027207e5d845ca896f200222bcae183012031329695d88af12de5d848c24bfd854645f24a0c7b70f1d044e08982a322b1044e15180d702263daa486c37912130cec080438781da50b2151d3f500ea035c75e807505460e1c4848bfd1b7236d4486862d21e12436486832d004e530c12489d712e2250485f4c119152))) (q (ReplayFast.packedGroup 6 0x3854884802d1c5625bc4a985010b1225b48ec88df0c9644947178689217e1a0431395ab103a41c4676912f1f7a198c0688ca10e322ee2344ce2b12de237c7178e15221200b44a985010b12140c279864b224a58bc30e8dd51bb2199434490710c0e5f02344c7a112da259c4b788df0bf2190caa897d903d21a22717c64b224a075c0ee81cd217e61d480f4e15808e3a72462d6690cba1c7431541ed805207b235fc5a117d5192eb17911d0642231487f86bf1c2a3ef406b8ec90c9644ac0698f4d0322442430e93e7035a18042d0951e9c2b38547a68601015e231487f962f1baa376403191091c5e407c01793bd0ce64c8c76481ad27ce22bc05a91129c5f385405786bf0c3a16bc9d294e89c2b4c7480f88c521fe1afc06e8ec90052037c85f8157223a58bca6c96632b4222a433481e312e244bca61894f225923164628f4d0d7e58bc88e8e151d92033c7de857312da444c8ec8e2f0c020e4c325962f256e5a7c89686750dea1d9ca4d4e2f8ace40fc8964e159c2a01648894e158c9644ac30088c51e9a0e4c35f8e150ad2034400590bf221238bcaf4896f12e21b7494f88a929aa407c2d792c89c2b01ac88e8601118a3d341c986bf2c5e18747de80e903ae19dc31285732b9616244b7836912a644b4b4b85670dea57a48844e138ace1d4c3a6883b0ecd2f1e9928f4c918b58bc88e83211c263b2435f8bc71f7a035485f864b22560cccb12810920e2231480f4bc78c9644ac199911d178e192c8958333223a39b488483691c2a44b2736d62f2fd5387e00580e49c27192c895833325ea22bc4b78e2e8c974474736864b1c263fec884834b1c3d3fee019834b1e99384e3258e13221200cc01b8f4d2b4a407a709c64b1c26387e7a680271c3d384ead2901f0052387a325c64b1c263d3274ec35f18ad384e88e81e11c2539ce02194ca9c27180430e835f10521974314862b221219842c497ca8c97180430e8ddb1bae026c0d68e13217e4aec0d8901f20e25384414906106024c5c999930d0c961674a7f4e13835a187441492ae9c23232450cc58930211afe7088f4d143244b430e86bf221200cc88e8e1320e23a74a9e809d035a06c419690bf1ce64abc0c8882922553a767fd911c9c271804afc8e9c8d7f187474e8e131d3a38447a6861d004e1afc29c85691f7a444cafc907129ce42fc88ac5af27491afe74e804b09ee18742d485110c02150c35f87af0c3a25ec74e503fa56e444a74ece111e9a407c88e8e9d1ff722bc4b78a191dd7530c8964e9d805e4aec96e90bf267a41c2739d0ff1e9a58bca6197e912de0ccc802912a93ef22b48ec940513ed1afe37786f70d7d384630e8d9f83c25bd240cc6750c02509c41d85bd103261da50ccd9f1e9a28649d890fe9b3f367c8958e111c2a4422736d62f0641384650c819121fd367e50c90ff067e367c50c90ff0eae2e4a6cfca1921fe1d5c30e8ddb1bae0cb4a2395c90f5e1ba42b38e112941137e2b384de9a3f19f49f84a19943242fc2b3861d0c0219dc37a931926be368c00d80152212444c9628fbd25ee3d3468f81ad2a7a5a7c4564d1f8c3a13e46ed8dd7292e4aba50cca191f7a18042b3962f223a15cc4b691130ce6580a50cce1522120e4c2b3861d1bb6375c9c8800b1a3e006c00a97f9018e367c0b986732a3a27fc0438a19088a09045074e1589ee159c70a459b8b36368a717d11d1c5758bc2b94e1fa77a3b226cdc35f1b35385630e93309c2750bc7644e11aaca5252703c02701411a5e02f8e6c85bf0b7c34b86d69bbb0794ab040b183be03dc058951a9ba7035c0314dc787d206dc47489249b87220c93d4dbd90ba49626ddc2352bad36d61f395b305f50fae216810f07d5369e3e086873099369602483f5058904fe09e813f018d368e27b85452b8d367e06484bf018d1fae3f584549b3b152c6cdc81d0571363e02295be9b070cf48fe4d738cfe5caa5f8c0532ab10c36ae0978e85cb355403c80b7061635cc1ef83dd061a370c17295cb17330d8419d832285cb01441728bf0861b59744b691d90ab201e405b830b17320ce46bb830d06c24ea467a4b99973235e61b08d7787be0f7419c83229733013427b965d12da47642ac83df07c22e648f54d73806202dc19a97831aa935c60e981792961359e46f819296db18341ee83e116d9350e2b393369a3f1ba4ae34d199052149a687d4c32b325012685c1c31305340e374854b2b8d33de06b800a97fb0f741ed835317f933ce1ee969a999f270c72f4bfd89c6123a5b6c20b0355044e1b0982c816f241472f4079882a104c204841700f20e4c0898905016e002c6798dbb1c2213dc5fe80eb1a16333c966804d009637741878d79030e0bc40ab8b6c999f241467980b700f20e4c0058e1117fa342c6dd8ccf00a238acac98d031aed33ce03c8393120a02dc0058cf717fa37e4b398cf29a0f25bc4ea4cf3816e33dc6798079072624140058bfd1b86600429e8da7199e0ccc04f9625035a51ec6c54cf780f2333c1998393120a02dc00583db07c233dc4b788af013e560c97a809d035a33bc67a80250b5204aa67bc9d51c4933ce05b8079199e5c0c457896f00620ccc75b89d50f0638ba5c2c393082a10241ef83db065a0cc4690804d1709333e0898d368f070f7c1ee9572816f044c03c83df07ba02dc1b087831a2e0da497e8d408f07) (q (ReplayFast.packedGroup 6 0x156e2ad8cf8a53b4a7432a55498a5e1d32a99c19b29854f1e023854d278d504ea098500aa570734a654e2f83f238ba220c1f10881549e8ed94f0a94f00cca5394f0a50f00b494392f4aa4715341ab9705282b004ca0a55218076033c054551f83e2475aa8ec55912a225548ec895d12e255846f686370ae14db61bd936caa33021422583ad062d0b5616a8022aa2f1e543e8483593ea20d2a8ac7f51085544616b8390aa03013414193d90672239429a86f70d7631343c787b9058953fe1eb83d9113547de2b591f6a9ef207431354ed8a6a56a2a74d23f0986088c114937f028606a2a70c7992ca60aa6aa489da85431bbc193406d805601b2002c2a9000a0a82a67c13d0c9a0892a57c1f103ca429aa56c2990c39528e1a595a4986307e461854a1aaca56b20edc1db0c21526e2a993caa92b5584acc94b8a74b16949d24215841e0854bb554658dd2159ca4a54438dea368aa1cc207260550b60d8942ca85f00cc5ca4d1dac663472a16c403115a535a732d24b0be11fae49a87ea82d735c42d281d30d0205ac9a08e64a84f22bc96e51d3a946474c676541983365a8a942c059250950360c094aea807168ca97522b803a06aa830c2991b79202616683952455201616b906089b320143b4880889ab13641fe84d4a7ff21bc88453f188ca4bea93ec79924fa594a9dfc05d273d4ebe023834b299648140eb80e8a7470cf4ad2539fa9e25664bb0539b819e4e7a8f6c02b23d944562a29114a7070bc430e536f8d4e1872988c1e9262132de42b8cb6978f153c5e34dbb886636ea96ec02f25b901d6116807486ff13dc1bf5367867260720c2c4f503090d962d28364837b0d240de494d893a2532944c56525114c9e33b93269b8711246e14bfd83aa2ff29aac0f72a950456906811487d71e941f547eb89521faa6cdc54f1b35161e3018586827700cc09d534d85066022108c21504210e36347838c8cbf018432f4dab80f236aa05ac55f01694d260ef96f892531ef44945337812e5032149c03505254cd62b393fe8d471a8ca01471389ee1c4a998c5412aa94cbe3fa8542874313141d0460d85e2009cb8188fd11620024b8c421b8c1a086cb5c53278c02579a716d1d912ba38b263fc1e50ab2014cacd85708ab7156c2fc92dd1c5e22b431b8c7ea623554433281af02ae4d52987c4f530ad4bde01990b6a5e3147c9c152cf80560bc403846898eb62074bfa8688a56b1534956c1d726414a86069800aa51b15ccaca94d8a517572c1b0932ea50b154cad15281a9c64a8495b52038dbe589a8f4c4512d35475e2b2955ca28b055ca2294d89c8f0ccc72350dfa136411c8a2919521be462a8e3c011283146f61a0936ea25f0f6c21f92b8a25b00c404e512ba50a37b2892c481223b11ac1945113b09e0b02884c741098221122d6c5ad1e8d2fe65fc9184a1ff10ac6da50df86664f8a81fd03f22e142fe25c8328a0e312fc1c85061897e2e5a65bc84f10aa32da7a0c0331e82028281fc335066643da80fc03328721412802d1711ea60cc47a34917922e47aa7fdc3ad2bdd3ef60f1957a8c3b187488e4f4daa5622ea775c32d2009138627082789d93181c0e486248c230d1c32e43018c220c02736d38d275d38be017946f25164b72715c0d12735376e06796c2816316bc058845a978f07341ab804701591a2640e94ac8c9720749a6461d8c9644946ed90bf0c3a3d343448ec9178e41c4b6180cf1f7a07c4bb0896d23b25584889461d8d123b245e390712f62407c32591251bb642fc9de91092c5e187467b8fbd03e206d415397608c3b1a2476493bd221200cc6ed90bf178e41c4303861d105238ac4b788af01364aec0d692b5203d376e3448ec9277a44245e390710c0e187434081c30c4a16242d2901f1bb622c44aa96589bb71a0430e93bd22124e847a6803311d64c5c87f968b22552f1e5e38f4d0d123b243258ddb217e06043408e2f035a06cc80f803d043a16946b88beb268203d4732d24b0b8217b2717cddb217e1a2476493bd22122f1c7a6864b224a17e4a9e88ad115e4754201896f1f7a017c06a8159203e51bc0f180c70ad63baa0acd22103a635c423f81589bb72f1c7a686891d924ef488480330c9644942fc81e9023627a40768c85203d2f1e5e3912b0d123b246ecc03b1d392f1e3448ec90c3a2f1c85f8dd583aa533a5e3c64b224a437c37d864b224a17e404b86891d9258bc30e88df2aa2407ca17910909e633dc4968fbd0dba5d844b691d929760d849b346898c964494b178e2b12da47644ae89670d1244ac6ea90bf0cca2f1c83880970bf207a4a9c86451f7a20ac88984f52d1e0614c2b86c90dba44b42b59348978f375485f8e2b12de22bc5e392bb1b32407a6eac689225638ac4b691d912de22bcb178dd520e237647de805323d60d845e38027013a4f9c19681ad190d37660df82071e9a009c04e968b065a43fc22e80d92d5537563448e2b12da476432591251baa3d346768fbd01a2375c9cd91089baf4fd40054dd59c5625bc457861d1bb6375c013809d27ce4b7419681ad203e1a042d28d7102b23994c0146899c5625bc45786891e9a009c6ea90bf1bb241c496e8c9d203d37666ea90bf1c5625bc45786891e9a4f9c0d6861d0d02181c9e7941f22113756715896f115e1a247a6864b224a18746bd92bb20e2407c2d297a08d13) (ReplayFast.packedGroup 6 0x570293ec42f24f95bfe40588172665204e409882526650e0e14383832ec922e6178802b117142d60f090b49a7b072c69e56f98a9a02b28ffc66723fd2f3e9368991179e163a100c4a7252e0804477c8ef12795bde166839905ed5bd691e89d90fa95bb624f95d0adcb07040de56e38ab24ed295fc357257d566e000959aadc3162499356df8666538c4db89bf23b222dc8f980012d155afe0e48607260a4d541145237867e48dc8fc56b9869e44b2b55c33105e25bdab4ec6ef0a9e150a9f0c7e508ad2f260fc8ced0bf22f226b3cced03f217e40778d67117536e605d865e828b0ccc0a290f08df31be422f91bc828b0cbc19693e1028a1ae430e4145a1a61874b4d83590dde1a6c6dc969308be5acc0a290650366403cb20c0f90092077c1fa859d02550b7616e8390a41f5a6c22f82832446607cb5f83f50d365acc16b814501f2483c0d69640a81700b4a059648ad330d2cbb25621a98651d4bc749118a9e0d2ca9048b980a6592445c91f285d75b34ae58573251a0bac179896d23b202cc25581331221586e37496098eae5f8aae7c33525e954ceb1080c6aa5b0254b0454c987a612848f1974693df21444f7542582222ff29fcc43b0f265cc29bac43524c708c4aeb5247847657426bbc8611aed472611d810d10ba574420292629cbf112493d4e57896e4dfa03bc07701d535e611f93752bb935de21a823f2b9e32526b2c7970af2265a6aac4bf284930f625f8c3c8edb15e4087859287d70fac92395d48b231da43b685909a5704d40b24d21833a02fc111414b8f5a110c1fd40bb829602ea68bc7a107d61ab44d2892299fb04cc11b95d4999f04d40b14bfd8f3a0fa449288a112fe27cc2c88bcf8eda200a5ccc1e12991270e00881a49217081c70583cf879e333c6f94695a3b25dca1efc6df0aca25aa1e7ce3f1be601e418583df079e2f3a1efcdf307be5b7c9fa83df1be601e418581131216348434a832d2c35242e6f988f507bf37cc03c830b079a0f3c68b8ce900a6218cae58d791a410f3e03c8bfd1be50f366f983df07ba0f3419e89c2879b37cc1e68d65016d0f367058207a77a37cc1e78099082a104c20484171a56081c05b86fb30a2009c47a83150c3a2e641bc807901b2044ca9683cd1cae13b42aa96992551081e1e7809907be0f7467e802712160de419180b71c9a0cb404e96ab2dbe22b41038d9307be0f741bc832b2a5a386436e81851c6d35068ed8bf09a5738fc6f982e5079d33d60d881e516e113a62ed85d51121081e10393f907ba0f8427443cf99ea0f3c6974d27905a0c121e7d3f5079e152420a84172a6a01a267ad6e100f12f3e4858d4091eb0de46bb4113979e044c47a832d2d3a1d825e7cbcf02252e6669b83351cbd23d669588f50c3a044c05b83351a6d270eb71953491eb270c089832d0f1a1dec1ef83dd07b623d435e8b99057d23d6089832d07be0f746aa4113822602da08ac5690cee084c98a41139c7e0454b5c88f501ae044c1a984150826102420b91c891eb5ae408a80d7022654cc71f93f51aca349c47a8cf4adbf034c06c96ab81e636aaa99d6b9022a44b406b8113082a104c20484171c7e4726c2888f51a6d44b606992049aab01346aa4e67a3924bd26aad00917330eb419141159c7e044cb5c8079016e2e646aa80df022a382c34a861c9aab5b7cb5c4b999732399c08980b72d720b946aa869b2a6535566aa8d21009a5aac1da97fc9aab105420b8069079d2e6673381130aae5ae420a841308120f7c20b83dd2dca44b445691d91aaa61445cc93a8adcb01e4b5c96e1a42a34da733d6b91cce5b7e1728d36ada30d841954e67a74201e2089c1131ccd5b3e1b48565122d5ae608980b70df61d82712d5690c39044eb5c81132d9e017471256cfab9638fab62ca2910ae2892b5cc7831aa95aae026983cad3b1e0c53456999cde198c72b569586c247645fb5691804e5fa2975c8b5251e26f42c492eb0e195a3632884c30292211c3c385c0acfb00b402985590ae6572c94696cd12da0b3421b91d9101202cc48095fb895604cc91e42af80a60abaaaec85b0fa9544e27b84fb0d854a3e019928f0a09308e29886288577307caae8c22855b0aec15687b707b6544cb7095fb2cdb1fec999566589660ebc277565b89660ec4277565988721f4ab22d73d13b158fe2528454ac6f12dc4234871896e21c42774281807e0a02b17c5592b4158ae4428766ac4f0ef4189562381d633dc073561f866a1872b0bc32f0c39582e14b861ca51b15649465603801644ea153c1e5054d57ee29e8022abef00ec62b55efa1a657ae0da9034abcf0ef4509428186060a02ae6c03b257d01de073807701995706298853f0e4d56fe2a38510ab7709ac44284ee93df1f8431c84af13dd115e2538456ab5b18e42579734ab53295401155a38a6e5bb2acac05f018956462a393f6aaf727d43e7557988720b3417d5571803a0caa5dbc6070c450cde2978336971314bc299865a97072e0c5db8b890c6a2e025dbc6370c722edaab3c375050e5b84195555d90b6309278dcfd900c63c6aaacc0d71e2a374c7ea428185020b025ddc5310a7a18925dac7972c7d2e0e5dd8bb50c822e0a443c7c50f8e221aaaac4f72a971c5435e4bff8442068e5ff81a2a0e314fc010832a85b3064478242d585b20b5267cc2d7017e41c2487c937121d)))) (q (q (ReplayFast.packedGroup 6 0xe64bb58c6687d311acbb243b9857e327c3d68ca70f52332c66a879d0b121124600810f085a0fa448e89251142227c4bf89f3199a30fc25a8591100e1c0c6688c8b077247128e7c79d2c2632fa666c7ad194e10b41e987792cfa33f46668cc50b9632fc3e195fb05921b5a1d2c133027230042e98cbe857f492c65387c50966112472f92350ef61eac3d48cbd057e319c1d482d709de10941888171045a04bc14583eb18010afe66584b3194e0b9c14c861d057e0e948e2d83909dd334e22785e5246a331442f8cd491cf094405f80e6837706ec64591c5194e12240dd8c8b19a6471465391cf13b6264465a8cc510c233543c9846f2eb632ba0ddccd3238a329c8e789e524a6276c4c888e713b224d465a8cc510c210d49318cd50376306c2388caf26eb127491641bb847e135426c839b06661c0c63381bb2efa332a931c48b183608fc269849d08e632ba8e7ccb5198a218421a87d4a38b334c6628cb510c2594c6698cb5198a473c600879910c210d44ed89e52482494c1f383e90206471460d823f24c6134c61f849f093a327c6578bb1027a094cb378c67052a4dd28e2c9e524a6334c8e78c0110c210d4b389749238a135426889c9193e30fc116849b195e04f4bc3567199a610d43cc89db24820fa408183e713ca494c8e78c0110c20e4cbc9822d04722ec461f967118ce0e6414a8c9f191602fcbccc0a501cd5e4eaeb84d3187e126c24f849d049604f464f8caf2f0f067411080bf1761473e3cc8861086a594c12089db13c62794920889f24a60f9c26a91cf05160e4c0b2806b05e20c4c633577d82065c92bb2d22f195d5d2624f84d0ae7b0a5492c560182ae58029bac31d19151dae09c863710c24dd421a894713ba261c3b5573598ce0ef45d8572b872a5d22b94c6010c51599e2d086269caf0c8404f476b8b721dac3e847398c9e1ce443a8e570902120c29992aeaa0f1eac72f41b991d206de0db80c1037108060c682009853541c0664739878621d424084830c9e30a439c83c310ea1d92a98c42d2e8930a61368c2294b70634b33483f8222043451a464f868e193a329ca4d14a20a6452d464f878621d432780e72dc61d04614464f8ca6096425b83c310ea13bc2078483090211a441f88470c9e1934a988628923f247c06097291e7936d63d182991b695ca60d78f2e907f1d043fb883f2e51194e25b8875090612049a388451926194c3278c22ae5308940d4801d25f91c6e92089db2bc5194e3fa87f7078621d49a386530e355b8e1a48762acfb1f04b3e56af8eee397ab3ec2d32bf5479ec2c86ce84d309a48f356678266080238dc5430e361d8ab21d2650fa5590601c94fc8e731ce4a98c71b0ecd371e085879f1b8d431e41587bf0cc2078c2578639046e04cc3f8865912660bb486342e38e920b8c3a7548d8a8e142aa10c2df0dae13ec01153b7856248722f7c7cb0bdd4ed6af2947900154dee1bd967ea68b1ba42a5856b2c964ccc9c691f6987b0b5c61e472186b61c82984c3490e494c069f2921927a24d12953c0332d1505ee1ad817aa25f4f94b2086baa16718143f7862aa107084c139507f8ab24aa2839c6f92d6538c62d09838818303040d98e311d61419e341972a9c6306cc84f8d8d933606d40d988eb20c9266e0d98e311b1a266c19992f72129266e0d9899b21593e8695397029b1b06cc6c64da18aaa198c6cbd2a72d15266e0d681b3036a41944cd8d8da77a422a4cdc02f133513865cd817109c1030606097f29b13599cc018595292d361e1b08d8586824c22293c8290b42149a6a3c6ef06925c5a671d37b2f8d33863fe92028c1b5a2c8ed91f2818306d40d9906501821684c1c88290ffa06b49e786050c0618042a2802f19c218341978333016e368462690728c1b06cc01781ad036a419406093cf0c021684c1c87fd1052338430286030a8a242c30690831b120cd4626906699c35fa42aa93012151183634084e319c21684c1c882917d64f3c30286030a8a0cb43068d471f52313419a8f9e8c1b138c06c98233119117e197860c818303040da81b320ca00bc0d6845f2116266e37d80b723ea20a42a586810a4e18a42c4964f065a5f1ca7e85551b2e41fca38832f20dd117e0da81b320ca1a04060806b013206cc01781b520ca117c07281ad1336338c6c38d8520f23e842ac93b512a659f42814ce3805e06cc199908d1f525314b4b810d2519266e035809908be039404e88af2dc63e9a22fc00b20f2423419990b7210903060da81b320ca00bc0d6839312160cec4cd80c11042117c27186813046018c7d18ce18ab2014c946965d029e25b4a10827288bf138c22f80d93119117e031948d1f45030627197f71336030422f838125ce4edc06c83c500ce0b9c89796cb1b21117e031908a81833384846908f08be1a0412486012b5e41a40608fa306c2590a670c1912166155ca98983888bf138c5fd8d8d211a423cb5798390b461654a61824912da41a48ec845f0f1e1bdc90e836106f24ea47d1499b89c6152c1aa882923ea1a24bfb8bfb247e42ac925899b298625bc6419089212232e63408663105a3384671885d197142ae3ab95c89337423c85597f1190615544cd571d82220fa25eccbd9024902c6025854501610ae640f834905715196ab29464a23b14fc010911cae33204c392570588e20ca2b80c81306b6) (q (ReplayFast.packedGroup 6 0x38d468a8d1312f538d600a801f02fa2f624bdd49712f538ce9158e330b4a411a719d22b09f613e47198e35292e37541968cd100fa22b48ea853f0a7a14c429b92490c5219cc8c5955121364cfc93a52499baa48ac2c491cf065a334403e88b1119a00cc0e7909b29e6055c77980d70692002a915c4fb09f238cc71a94971baa0cb4668807d115a475429e8531003e116c315909b03be411caa889ed2315473e8c88ff71baa0cb4668807d115a476401994e72ac2078c8588ca78a7a329a8e2c015003614dc05f95329afb35f4539824114d546fe29884fb003e27b288cd44b0d9d3fe602e94a69fc31ecc1614ecf865a027c456895d0a7e13dc29b80d71e363b3c8ae8ee700ea5e3c8bc86c927813b3e04f88b112aa00cc28181911d9d3c6e00d8537074e0eec0644ecf8d36037c03c8f1b293a34547674f1b8a7e13ec29b8e3528e64652767c53f09f614dca398f0c9c4b0a7c7c44de388f20ca26f0d1531e12464471291b69bab037c87a4d8d86a6315a6bec237046a2c0265ac53f1969334e1b095ca815314c400a80a90902029a5d2d85b13990a7e298801503c25bba06fccd301be0a7c0688ff6853f0a7c7c440df853e3e248c8805d1afa334c06d91a50a7e037c9458ece81bf464466891a5174a037c8a9802d2d9a237617682f5005a5314280850300ba15644ea9795061a572c4b689710f8227341b391d912ba22a446e89b527e64f7a6beccd301b60a2c06f915309ee3c24290938306262a32693c2f12d992e9605780df22a6334c2988ba500d622e4a0280e523b225b4a6192ad22452e962b280df22a60a7c6698d27256e47644b685731dfa036c7bd40df853e334c06f8f88933757ec48082f6853f334414f80af00c646945d2801f19a6334414f919117ca06b400a8d8d0b12049404c80af01ca266c6be8d7f0a6213ec3408d88933706b48a9853d003e266c088810d035228d451d846708de020c51c8a31073628ba6e1d4970c5536362af803329f92f962af93ca974b026414f80af17ca334a47fc53f0a6214dc99f8d8c853f33440198cd3002a007c6e18dd522a6378488c8fe12e060cbc06a88b511623bcc47f88a92c9e0bc45d292cf0b12053c004829f07c6043c09490469bc337548a98dc319a200cc6698ff701aa002c37d8ff92246378c6f08ecf0aa63c6c19688132b82465e34d97b69ff333446698ff701aa37548a9946b065e4bdc77e4dd58132334c27b8dd49e3701f444c964f28d222b445787a105da25744b796209b87469404c8cd309ee370c6eac0d91e35370e6688dc300fa22bc4b78ff7276a530c97b91969b87454c66883331b86002c7fc4dc3a2a60cb429f80210652370c19980b70df213e473896b29b8714fc2988021002a5f326dac3b5272534de29f853106aa5c622adc0c10ab5349e2988f711baa3bca669c0150036334c66a9279002a006ca20806b045a02142f085c90baa27fc5128a17142a5d3c21d813524c9335627b97f899a713dc66997f90a6237547c44cd389ee45d429e8531234a46442a98573283e25ba668c4f722e9333609a843b24d61f4220dc40f0835332e8ec93e8997f4e0cb6549a38cde268c0af4cbd8dde11741a4922b065132d60108328995f1ed45554ca7803e069423a81aa993711741a496069917329c7be869b0d72322c1ad8f5f1e5200dc64d8f871b3a3e247ba866302d1326e35c86b1193634ec35b8d37271a152c6538f7d19161be479485612d6a3cd493a86232b7a60e43308f891a4e3d0a653cd3b1a6e1ae435886f92d66152c64d85952a5d327e45d89530a09322e69d86b91ebe34dc34d86991d0200b464f8f431eea5ed46458f7c993f05e40248d3b1a6e0fd40e8812301f241ca645c5a50a961664b97952e87c30f8407f96b290673f240318fd48ed31da44194c3faae206a248cc3332d9e0da4000891887130e2437a8459065530f6a9392ba9837112c61e4c018f261f844014bfd821e54c25f7c445077e4a625d8d2672e91261614183412e1925e63d486bc8fb32b4442e8ace8faf1e4cae887d1080a4992030c06130811eb621d926b07d1164609e84c30c9a089491f951a87d31e5c3e943b98af2333c4bc8592874b1e7c14a83e72b665caa15fc42d02161e7c924424b90f6397a0c3c1871b8633420c3c7ab197a1e9c3eb818704960ee465a424b8f5a329c0c38c01085a1eac65e810f0f4e3354aef892512fe473c2e58cc510be2ff20c3c7d70f5a329c3d58cbd0bca174c6628cbf030e30fcbab898d24a6092c65a84290942334c11c84d284971eac65e87ad194e061c61f87a719aa1f5c2f28cc50ba632fc3c883a517de044460d9757130a24dc15f83e9193d061e3eb87d90f52332c3d68ca70f5632f43d38cd50f22061c1258cb5096a0954277859108565cd22c8d1bf2e3a322c2408c1a84971eac65e8187027a1e9c66a87ad194e1ea4665879108525d1cbac971d0532040c60d8c67049659bc5d84187827a174c65f85790fae1f643d48ccb0f5a329c3c8877b0f8a24744929241114224d44bf894513e65d54b09858f1836040c125818700d632bc0b982c90b22327c15f8c3d196a319c2148db48b2332bc3d68ca70f4e33541f48591085232d2657c7d70f5a329c3d38cd5096a12ec65a8caf19a62a9a2c8c13d0fae1ea466587a719aa1dec3e283e9196a334cba484d92daa) (ReplayFast.packedGroup 6 0x5f3a82fc53f00420d241944a5b94b6417c5a5884f1691417e42a885b16d1296e5b28b6710a22d1a394c4670651113e5398a5915de296c51f43ff86920ffc227807f05ce05cc06f84f7154a0e545608b070226383c40995c116161ca4584884f241e2c3239ec4fb0e7a470a1ffc17305ff13dc89c42f985fe0ffc17c4e71a0be0a5414b8adc9b870b3c930444f82e613dc22791389a27344c5b488591691344e42f885316952b1642f886116c9113e06f807f0732426c26281731a26113c6f0920f154d2afe7388b6510c22d22227cd1309ee037c26690d300fe0e6c1cc909b24962afc8db885f089d2afe29f853109f613dc392871f06b6370a227d24b02e6113c562920f157d113e2f2844f158e49ec3bb9108958b492c56285db0bae2c4a562c17309ee005400f8129206a2b14591810f147d2b168e78ac5241f1d043b251cf821e04444ff82651455344e06f84f700fe0e6c84d8015003e09146898e25249646dc42f885315ce2d2c2eb85e502522cbc93f8a4aa36f2aec572871706b652b45a94d1390ae344c55e4e55891239528cfc5d5165138965b3885316c9344e42e885716d21c645b1444b81be39c442e885319262d9a21fc0df16162c24427885b161a324c580414d88da120c194407f80fe053484d843f098a0c6a21fc0df154e344c54c431b95321114583414d89ee382c7078813029a0d24ae0831b07735c44394431b81be05cc27b913900fe0c6cae08427081a382c27d84f91baa10fc2258317233e2c2456a8793109e216c5868b01092248fc91887f90c8e1ed47128aff15fa01ac1dc519f89ee133442e8e7121a612647c1c26514490c6e27b8a9d1616113421f84cd16ca434c513886106361262738c85d10be2d1a18bca4710ba28e20a6c07f01be11242228a9b21362a744278a9f029a1ce4502414d80fe11142248a9b01be426c54e884f153e10f427b8021002a570415e8b9d221246e203fc4f71c16383c409853f0a624c247c184f71c16383c0b98e71236e458403f8e6f23721d047fd82d7062e52d48cf407fa36e01fc3a091b880ff13dc73891b722c23e0c0b991391c16383c06f801b003e568c7fd82d7062e467c4b2952521a613343348b0d1616283c580884f00fe02fc58485cb0299467e1b084f722b2154c89c8e0b1c1e14fc29e84f91faa017448b832d2b824b64b5947fb8ff65accb804e7189ee382c70780df153a467c6ea927b0f5239c28cfd19f01be46dc8dc8741153e2144549826d140946e629f802106920c928dbc1730ec9467e0b984f72272037c86984cd151613bcb2d93fa9f0713ec16d8a99213613dc7058e0f01be3e0c9268e70a13713dc7058e0f102541d658b82db151941ce27d84f7004200545ac8b5115721b4c16d873d15360b045678297072a43da809c73b0da53e0e27d86d309f60b6c39d8a9b153a213c54f4d13889a344a7a2c7c70fda4cca767c4292e8d39c629f853110260d243934e6f8a7e14dc5f784452cb61d4a1dcc10f0771394e5f78263092d38d627b80830a4138ce58d8b1d109e2c7a712c313062e1044b594de18fb22b026eacd4515391ca627d84f7004200543948dc38f521b0a6dfc5e7010d35feb8882bc9a2714fc298923524f61ea438f477b88121dec93d417389ee383c29f80211a2635fc91d81729a6f34dc5ad4375876659fa0b9c3550a7e14c4689811310261c9c27b84fb0d861edc6df8521022614fc010801500360c94bc68375076605cc0434ccbacba332c4b64dbf95522a3456b8da5852a18726bfc3550a7e14c4689811310261c9c27c90729a8b2a2c42e8a9a9a6f2d6442e8b049a2b2bec58d885d1639344e1c9890b1a6d33465b18b5f10ae2c1a5ecc53d0a62177c2f28622954f2d845af885d160d0a7e14f8b4491ff289c18dc26516910a7e5b0885b16bd09165b1885316c1037e27b9175053e3e245ec811301be0c6c553915311fe464412290f51e1239c48db959328d6416c907861c97b323fc122853f0a6239bc5ec4aa787260f3c55388ff048a14fc2988bd989f614dc73891b7270a1c92553c8ff2322037c8db80630eae0a8c8dc48ff91fe38940c88cd091ff0a7c7c48cd122a60ccc37d80df11321a6c87a9191063609140108f091bc2564c6d2905a8637464406f829f234a01e429e853109f613dc27c801f06363d146df90d9190a525c809949b035a23fc93a862a8637469414f8aa70aa6007c6428f2b063613dc14f8f65006e351406f80790a6213ec00f88df12a614042c489ed12f63e0caa88f38954f007c64284f722ea469401980930aa6037c03c853d0a6213ec27c94fd272e16240d681b51afe370a459c021002a006c00f9714848b0a7c7c4853d0a62007c12288b30b1241d24bdc53109f613e4a4b845a848b091485848b399a20cb4b274245848a3344196807d116225542c49618848b37540d891cf065a334403e88b311e60a7c06f8bd9048a03ac767897a848b14f4298801b0a6e031c5008a1503c61234243848108ea188c5138a0b141e2834330879d08522a9c12289f112423ffa5ecce33239e0cb4668807d115e25bc29e853117b212343118661297225ee4bd8dd5065a334403e88ad23aa14c427d801f1ca63944828955113da467a5ecc53d0a6218ac4148cf692f73344019832d00fa22c44548e33002a007c5ec814f2cbe14f429884fb09f2))) (q (ReplayFast.packedGroup 6 0x444a1a6c2b105f211341a6807f0ece5c4408480df224a1a2c15882f91a2e217c1458ae1168a2d3c3d18ecf0c32172c4928b29166a25fc2bc858e889b008400a8d7f05890ac615882f9a24a14fc0108cc885630424892817300fe037c27d84f709f2113434d82f911462a9c55f91710c321eec2488b6515c63894381923115720ac490784f703b2077c0e781e1042e23fc6a28299220a42e48348f4729ce3ed247fc53f00422a42248c2f9089a1a6c451912501be042455f86190f7605cc27d84f910ba215c5b4923111fe1242548c3b51ff60caa451c2f90212449406f861b114626965a2897790c22d7a451c0df02120be4892861b0d5a1f1c27d84f923711ab63568b4b10ae2d1a356c86110b22d9a17cc2f90d171f1427d84f90ef6525a278c4fb09f2525a17cc44d0d360be45728d530f460424214912509e2186459685cb167215e42c7898111422f647ff8a4889e314f4298929b0c450be62268109224a01fc06f84f710be228c4bb91710e0613c417c8ada89e3037c03f84f722e211343818109224a0be455182b114150be63cd84f709e20a648828ecf03b2077c0e781e1124642e480b9069042e3d1c4d28907099a025c07780a10d5a0be4456868b1a9925de3cd885f15c22d142e582990c322cd47678b290af246ec49248a3889a1e6c08480df10be44944518ae1168a172c30c8b35165215e42c789811142577c2f28a44914711343cd810901be217c892807f09ee45c43ff8ac5150e2a4c1e986190b962a3c54887c30af2163c4bb89811146228434f8ece958b01fc01087671b6a1d72226c109224a01fc06f844d158a473c5a9885f167a48ae2f08b14958b13dc3608b5310ba2d42226c4fb09ee186c2268edb167a21845a8444d89f613e43e291cf23722d3a158c2651589042603f84f705621b04892817301be13ec27c8b032456044c0848b0b0c362c042268a8b24e62c2442a8b0d0f8e525a226c17316060424585807f09ee48ac8b881130562449427d84f9091a4994a4b8e711b89042603f84f7245645c4158912502e6037c3818aa5089a2c24427885b161a2c049358109151549ae892807f0a7e00841da81d908ea2b14195920f1ff713043a09510889b05cc03f84f7245645c43818aa5056244940848a8b08ea1132084c4f722e23fec88284f722e21c0c552853f004207640ef81cf03c211d47fd90b9202e085c8348f470212539c45a8fb512363c6c87b96d1073d0ac6915912500420ac400a8173160601fc27b917124ca0b141a68766a4cb122c2438b0b0e062a92915c173160d0ac6145912502e601fc27d84f72456123424382b116162b54545879f08560f9c92089db0d7a1ea4b2c8b08a45744940b9853f24ca48ac23891bca4572c2c06f853f0042005415e971116122a9c4278b0d24564eda932c53f08f246f27fdc70305322a942438ad49993121cb82444d8a7e0ed422683111ff633226f1c48d0042378a931c0df16ca215c5b48173154e14fc010922b064949263db86c4a45714fc01091090ff20ca2907c01b0a6e031c064874119252b1629f8021158923fe06f8173154e01fc29f802111fe289c562c0a50776039c3b18475293123fe56288fea39f13ec27b91ce9a2f01fc27d84f712f20a2c010801524960b0c27d87dd05b61eac5ad8d170bce2c7268bcb530d0e2cb45728d171491473e3d486c4a38713dc8b8512582e6294c06f84fb09f244948e18a6110ae299452f87c72371470e0b98a53224a13ec27c87c514be46e60899496a24b037c29e85310c52298c315885d0bae2982885cb5f16c6213c5b04fe190aa2d7a72fc53d184535866b09496940f008400a87af1fc1053629f802102990fae2988015014e0edc05643b182660faa0b9c07f221605cc271876682e714fc0109125221614fc0108173076259fa0b9c07f09ee442c72f81730152037c29f91c3140e40148de969308ce11b48dc51c3815214f400f847b08d2120c0d491b989ee005400f8a25144e2804427891f1452048c2239298a36f193491f510b82e6288a81fc4f7207e1a0448f503f802a007c09185d90255397e2249235207e120472f87ab20bf14c429e862aa07f397c3d48449246a492c0b980a900fe14fc27b8021002a0b1482f910b064a0ec4802d03f2009442e0548b61169e008400a82c50a7e13dc3818f61221639c4197829d22762a1c1d4967ea0bf05cc503501389f6404a6a9ca9d16a652b45724a4f969e1c0c5b0497b89f613dc0108015300a1b022d8c0df0a7e008419283292cca1d04236844914b505ce03f853f0a7a14c427b80150a6e007c8b88e0f1c1605cc271826304b209b489c81a5211616c40568f5f0666293c0d99349206916c629e8531090618a20b9c4f700fe45c40b985b112f60d1c7af497b80fe0ffc92a8a5e8b6314fc29884f7002a02b47af83ff149e0ccc19a91390c3a0ebc9ec43ff89ee434c7058e0f2bde06c4845830112f616c499941738a7e0084892407f81be13dc0b983ff237212cc03f826922c246dc86984ef0cd210f46a9846b20bd354e27b90d322c2005400f94cb02463d7c6a99034a36f13dc7058e0f102614f4298826304da18a203fc0df09ee0ffc8dc84b3236e382c707807f05ce05cc4098a2714461d04514884f144a112427784f7002a006ca2097f8a36f13dc7058e0f02e614fc29888130692) (q (ReplayFast.packedGroup 6 0x2d5c2e592310f3a10c43e082cf166a2bcc09a83d5093a48f448e8fff24962b8218bc17300ee0c5c22585d7089a12842f08b1e894314fc29b85cb236e324c11387df0bc2128492683a70e9912863958b19151a2c3c58a8b1115d61cec3ce857907aa369c58b444d8bc22c7c11387770fb9112e06f885f09f6344c563968d093e2cc43e1844b24961f7416d8adb0f562cfc1e9842916460b4c58985e7147e04d4b42444b81be0ee4053431782e601dc06f885f062e029c5638a7308960ee62268b3d074f0e9c1dc444d8d362a4c010801524960b0ca568ada8897127c06f885f09f6492c3ee82db15b61eac59f83d308522c8c3e082d31626179c2508a3e862f05cc03b84fb0896178418b832d0772175c226924b05b6179425e8ac314da2c5c56b8a3b0f820b4c214829d0266532225ecb25159229d45a68add1482127c3e082d307a610a4250d5df0266478a226c17308960c5c03b85e124962a345618ad708620e92225c07706e7178458c431782e601dc2f08a5502e601dc2f0801b0a6e03341b98aa9062e284a1d3c71708990dce0b980770bc20994509436f89f641d203bc0df10ba131400d853714c22a9c55f88ff06e601dc57a87f9221203341648ab91f06289418bc3bb2f310b2629f80212ec501de1b980df098a217429f802108a21f94225831700ee10a45718487065101de06f8591157e114426288ff097a2a9c03b82c915720e9cb7142c98a7e0084196832880ef164455f826107aa29f425084c5154e13ec29b8de1144a01dc55c83972c7e24e449d893712262514267836f05920b4c36d8d3686df23dc0f5836e8b232afc1308a7d094223fc2628aa70a6e1cac39d87411a6e37841698a2500ee2ae41cb963f121e0dc203bc3bb014a01da225c7e507aa131406f885d157e23fc25e837314fa12845538433046a04cc22588f70b221cec3a08d3705a637822c8c2c901be2a9c27d86db1a6e0b4c1678de11baa1304b9c83ad0c5e0e44057820311de115225ec0df154e13ec3e087c31a6e2cdc39d86db0c8e1064424444b81be21741b98a7d094224e4916437381be23fc55f84c5154e21742618251089646dc326968d2bb21cac3a08af5166e34dc66d8de1192e0f543f282d30b2212f406f84c5154e2afc47f864d0986576469b82d3076a04f40c48229252e02bc907893b2cde244c6ea839906e51646261864d01be21748db8af508961d0464b968d2bb2336c59b82510b22037c42e82d307aa12f65238433026a23dc49c922e876b130c12b94ce844f130cbb4417382e6089a1a6c135057d0be62f2808c844f06b406f8abf098a14f4298862b0baa3452084c83f15b2042c51e407f80fe089c0848173835a05ca158cd13161a2c2c4288b00844f1a2c03f41b78ef63d120b9c53d0a6218a42eb862a814f2d8442f8b4480ff04240b9807f01be13dc1a681b7044e0ac45538b6522e2029c17c849116a21c0c55c925514490be655f801f035a14f40d4903e856306dc084834d044e2bd430b801f035a14f40d480df09ee0ac44358a7d031a362c25e4227836e185c17c8227076a0f6c1ffc7b31e890be60db80df10ba06dc084834d15ee037c0b98aa7157e029c00f81ad0a7a06a427b908b1ebe06341ff8a7f04b6289a0dbc617003e04240d6853d069a06a40b9807f01be13ec27b8b0915d21ef41ea82f9154e2c2c8b890130f261ffc42d8d37160206dc535843f09865a34326872b0e822bfc4238de10eee0b4c35e8b030d0e4a0c8ac9169135e16dc4cb42f982e62c2430b87bb1e8a1ecc3ec4227821206b400a801f05f2089a30bc17311d22a4456a8b0901be2c344278b0b0d5a04240d68015003e185c3d14a9181be05cc4748b09161a213c17c8b0a814f04240d6807f0a6200540569255014d23a606f88ff11d2215c5b18979822625de27d84f709f2383ca4b48e981be23fc0b986ad16be044c25ec109035a13ec27b801509f2007c17c8617292e2b8c0958b2b0222358a1a6c109035a05cc06f8015003e12f435688e911fe11cc30b812b076a2cac1a68ae291d3037c0b984bd0d5a04240d68015003e2c24586884f161611cc30b8ad50f4704ac3d146ad8d5a4e0225ec4f909f648c4413853f00421fe425e884526f605cc03f80df0ece2a9a0dbcae9035a14f4298818d08ae24f431588e9036e08bc2ec8a38924714f400f81a9236e069247fce2510ba215c5b447d9821206b400a801f044e1f62451c7c70fda044c99947d982e60ed456a87a381be05cc08487bb0f462c3442a8b010c2e2bf41a6c11106991eee0898b068f471f1c27843b581be13ec4308857076a185c3568b450f8e1fb40899274876b042429e8531035a189427d84f709f2007c413834d076a1f1c4359231292e06940898d8b0b1f29ec0c68af2876b2cbc0888ae6869b13ec27b84f91ac6358217cc4730a7e00842448328856306b429e85310d5a2d1c3e387ed12ee044c99987b10c49042617c834d05620a2c084817300fe037c29f84fb09ee0ed435e87770f5e2a9c2c78ae316ca38942148ecf2212248c3ec89072dee4edc6ea458f80fe13dc06f834d02e60ed427d86bd0f5e2a9c084885d24c6495451343b585f20d34158912502e601fc06f8021002a0b0c162848d154e0ed43b3449189f613dcbcf444d89f613dc4bc434d869a4494158807f09f613dc010801512f2) (ReplayFast.packedGroup 6 0x95c535843f09860ed4111872b0e821cec1128a39015e378469b812f087612941698933240e27cc1c988070df6002a12bc4f909f605cc03b8b0d040248c49258b0901be216c58080a714a614f429881e3035608bc51c85d90c55091627c84fb02e601dc58682012462492c58480df10b62c040538a532d1a173453581ab045e28e2100c07724962c2406f885b1602029c29e85310f7218aa053c0771612037c0b98b0d0c322bf468a85c915fe08043bb87b7044e2c0c53581390bc628e421d83e924e2276431789ad014e210a100cd1509f213ec9188ae907aa1f1c1ed93330fbe172457f8aa716121ef427b90130a4234dc2f1806b147210ec1008b030d0e0fa46b289da840310ec27b8b9d05160ad46ea8245176a0bea0dcc53d0a62097c03b8257037208042eb905e84af080429e853104ae175c133862a84bf076431442578a7e14f4298802104aa0ca4235862884ab14f42988251890218a2100c0df04be094412b825510b605cc10088b284af0f0c136829e84a3097c06f825510b61ef40b9807709f613dc00d8aa7161a2c0412b8a390876098457483d504d610fc12884c30c9a089c12d872b0e821cec3ab92e5124608ac3bb8de11a6e1af409784a505a62c0c47c89b1250509ae03b825501be216c580826b04c305cc03b83731619095e06f825510b601dc5808173161a097c116853f0042095c13081ab26f6553a12fc0df04aa216c0b9807704be2c34580831706e719ec91f431781be095442d807704be2c0418b825b141d0c5e03b825f01be095442d8b0104d708b40d581b984ca283a0d5c01f0a7a06ac03b8a6b15d21f940dc8a5284bf037c12a885b045a05cc01080150036007c12f81ad0402296c14f9715096e09641348a73147e0a5457783d50fca129c9f0844f127218bc62793472bb21d0459f82d3158d080606f885b04be08b412e826d04d6288c5018a2913fe080414a8a0c840304cc25b8a2307aa1f942538457040224e43178c4f268e57643a08a1d05a6282212fc25f04ce09b4500425f8042005400d801f14b2098cb8a425580ee14fc0108b0904aa11ec394425580ee2c2457183a704aa097c5239531021629841318a24857f1ed4393425f80ee2c2429e853104be18a214ac53f00420afa12ac0df00ee2c240b98b67074e0a7c29f8021123a24d414a8a4704aa097c53e8a6127c22bd415fc7f908d24424192429582e62d9c14a8133026a29f4b468b36852b01dc5848ae3045a289413182bf14c105ce03b80df10560c5c52d910b02e6213c5848373052a0e9e1368a24852b037c42783a70fc20efc2588ae30f3e14c40108015003e13bc234846b088a111c55c80ad14c22a6c15e8a4702460ec414a810b1142405478f89f30666201a1dfc0df109e2b8c3f087bf0a7e14f4010801f15ea12a41d38cb5090229840d483bf15361114b2d832a877f106c3cf83d308560f9c56782cd077e13bc25a8a7d08ae063449c9065124223dc117971d0272291c59585c7166d0efe1e9840b088e291c0859745123a57ec1df923c87cf10ac1e984b30e7a596c5ac8447059e291c0859745123a24d491e8457077f04d453e8b370c9208921d8c427088a0f9c14a8a9a86e70c5c03b80df02e6213c584882b2216296c29f8021087a0dccb2d846706550e9e1e18a2486e7037c427853d003e08b412e826714fa0694530837308ce2bd21b9c7e10373115c0c681b9127905ce03b8b0b02e611f41b9905e855b119c1564373862e01dc58580df1056442c1b983c3144d0dce41580df062e442c0898077161605cc3dc83a714b610f41b984ee874f14fc29e841d096259b21b9c26d144d05ce0b98b2d062e037c4158a5b0baa38ca0b9cae500ee2c2c06f83171056442c52d8173074e0ec20b9cae5062e2d9406f882b221613dc54e817306e60a2c14a86c10e2e2aea1b9cae5085e1e643e989db24821874b56837328910ec603b8b0b01be0c5c415910b0226296c29f853d09f211141df831105160ec43b384ef083a12c43fd43b1845a09741358a7f076229221d3ca27083210341e1826d09dd0dce03b8b0b02221204531431781be0c5c1b98b6110a22d1218bc53d0a6210a458e83a701be214418b8b3d074e48aa18bc53d0a620c5c214c5e10773176c311431781be214418b8b130bae2c3a18bc0df10a22c4c3cd85e52496172c51d8ad71622043c18b89812c250c5e4508bfc8563178457d407781be131403b882b10a60ac416388fe814f2a9c39587410e76378469b82d3250501de05380df098a01dc68a4245954e0b3c1668d370e7a378203bc077014e2d9406f8abf098a2a9c5b484f7202614842f185c90baa34dc0358a4916722cb409a82451baa38d451342458f2e10d416783e924c2278c2669408814f01dc05383a716c1029e03b80df048a0b1c053424580ee09145a482c78bc22c72122c07716d2404c5ad87c124962b941e98429163a176c59681730fba173c2f38777167229249ff813504822b44aea849f05a648e20b9cae516a6008400a8a9d058652b203bc0df10be05cc03b8317048a344c05391090eee1f741dc4245862e05cc03b85d7048a0dcc2f0873d163e172c88487770fbe1fe42f287dd151a2c3c58a8a3b16222bac58b8431059e1e7409a87c30af20f5424e82c6848b037c27d84f92e221ea492685e5074e09145948a99148a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2145134427821e33320a4c4f9029217021dcc4fb09ee1e443c9879b0d7a2d421d8cb670c6a2d1a063c43b0fa1022621d8433161102165098089018e20ac053853d0a6202141dc888a810b031c0448a0f0946284c04289ff09ee148403580a7109a129429f8531110217242ea8a25142e28543c9974f239233344ec8a010206043c94a8a0b2bc2121cb92872b0e4e1d821d6c4b92d35022606387e11056029c42684fb05b6044c29e8021002a006c29b801f088a220c44283ad19aa022450e8a252e2a1e4c3e789d9252a0efc16b8a031412201460d8a170caa18d472c43ad814e22144418445018e1f8442684fb05b6044c27b8021002a006c00f8521010a01ac50e8a252e2a27fc21d955d13b2278c94a889f077e0b5c5018a09100a285c31a8d2b2e4e08f4506846b14010b5e39895ec857f0b5cbd140c7814e139406380a7057e28a44378873075a0ec4507822d014e213401080150036007c5129715141210d43c98239047e127c3e88a0314022764261813d126a08840c4819d2e762832042c4f701090ec601080150036007c2f34085810a148215fc0c714520eb4053886f144a283cb768a08818f0afc51485370036031c06481130f8e471466a42bf894a164429b801b01920b5c06380a709ee008400a801f076214840358a2910de21cc3a084bd0bda1d8437d82bf2d360c4421385d70bb2179e5079715048227fa2ecc5d915fe2cdc4a68aec8bb334ac51c8a37129a291a2ebc0a7109a234446d893513ca5d2c2d8cb0926ea2bd215fc53f0a6213ec27c9231063a0afa2c8c0a709cb21d451444cf96ca545c5a944bd80ee13e40a485c10cf2608203bc077014e2c2a0b9c0a702e62da2253ca4f156d12962528a230a7e008491d44a5894a289466a8015003612f2252ca27094e029c50283930f9a1e4c2678889094a33540359260899f28141c984fb0eb21b4c66a8a1d00d6370a25ecdbf0115129e27280a6894b13ec16682cf14121d1450e44a189f613dc3c8879b0f261b145a844578c6e2cea227c49d09a1113627b85211519112e27b8521162a0a5c55442f98c060be2223c5412b6d10fe3778c9a88570764833442986be42d2126c24d1a410fae2168ffe87d3111cadd425784ae081a1f3c0330a050efe42895ac876f15346cf43b588760fa21d8c2d72a310eae1d58cf884971e9c12540a78ffa029a1d6c3ad1ff50e9e009945e816b009c05a43a5804e27da0aed88f02b90df617a892886e71e74a82431b805e2fa2078c3d901e10c5e36f86a285f31e1c39f42b19a164d6214fc53526610a762a58688852b1514462425786662e1212ac55725490926018824881e708b407942458ac217da113c1af26ad06e627a98488357342c1be40a9944e029e11380df015206ac14f8a5b014e06e429f8021048a16c4aa78328848b037c05481ab0042005400d801f144a216cb8a4227814e09540d5c1ab0bc6089c05381b902e6008400a801f048a0a54525829d04ae2af415884b108ce11ac2778ae714ca048c222810b045e2a7c15e9256856305cc0dc80a7048a0a545258cb504af078c2408469194e299417c8af8848b06ac11380a7037213dc00a801b062e0ac45f7825712460914235907085630c5c0d58227014e05cc03f8a81053a12d418d962b02e606e400a82b12996039c514431b975e002a18bc227014e06e40b98295150212d414e841b0ce60892158c173014e06e42778445153e008400a847d15ce120455e82bd1b490a761e18a28852b06ac11380a7037213dc00a801b17de095c14a824520e1095e1e18256844f06ac05381b902e6006c5b185c9053a1ef459a822707260ac4570846708fa2bcc52f892307aa178c522843b026a0be453d8c930c9a1caca7480af25ca0e041de8acd15320b34ab642f9845e063483242b183560ac42f18a4485630a740d5871b17fa467a14ec0a916bd09ae00580e884cf14fc0108261876e0c920d5c1ab1631089e053817316c612dc0dc807709de111c21e831b148a2b8492e95e3156e276c240924114be042ca9841ab814e06e40b981ab17de2c7a0d5c0a9014e06e4113901304c22a6c54b81ab0f261ef425b9299083609142138447087a2a145178a8705a60f4c3e989d913b657ec9208a672a6219340858225039e2932130cb1b0872284c1e1873925320914554843d15860e9456b4245a532103429f802122121d043fc97a30652193c9074227815238cc06f40a984c2178405441879ce22a54543829d150502a60538173030e029c22481b910e2579c11383eb0152029423e96650489089e0dc80a704c2112443895e704ce284c0dc80a70892098400d85372cca038c06696af044d09165548ac3151a091456b4267802a006c17c4261814e541c12fc53d0a62188a12bc0870a41091621583a483570f0c50240a780ee029c0d5853d0a620ee457d41ab814e01dc15840a780ee2c2406f80a715aa1e7c217885b160206ac68a420183f241920d5c5c915fe178c2ea8a3915fa043c7ff812fac2625fc49240a782e601dc58687c701be13ec27c83db24962c2442d8b01014e294c100933324621f7c574824515fe04bc317864d14d606ac22b8139045e24e451c89870bb2272c57e412f80ee13e427d8173161a08049188ae907aa06e49258b090f26037c42d8b01014e1f1c1ed93330fbe248c3de8aa700fe) (q (ReplayFast.packedGroup 6 0x13dc129436f8f2610d415487d0856f1e4c21a8bb10fa1094e15b86c2847f0f8c042873910ea029c55d8e5324ba2a720cec7df100104f63e384fb09f21ee4918878f0fbe06745a8879b100604f44f5419d8f26050621a9730827b24d42d8411d897a171c51640a98f5e3d12045c08b162602a457d8b19023a050458d8861086a037c129836f10d22c7409e84d5128e2774aae413d963a2bec58d843510c2021429f8021002a006c00f822d047e08e4ad48a6d098604f4aae89e524a6113c575819d044211d4133c0bf0649094e57d8b1302822c6c43080df086a008400a801b003e222c129823f2b52122c23c8ad70f762bac93389c884a72c7c2518b131636218406f8435022613ec27c84d704a61f2c407425392864a544a389dd16362c4431a87690fa1050657d814104ce2c7a0a0c1130281047658c81130152022c134811d028321bc3518076823b022c0548b1904d22bec5898b1b10c210d406f8869163a0dbc0a0955d13b2279449a9253077e0474aeb8a6c823b022c58980a915f62c641348b1b10c2037c4348b1d06de050421a955d13b224d429e85310c5204f40428253023a0eaa1dfc0850042005400d801f045a08fc11c95a914da047409e83abacde2a341cd839915522b0c18e937515d5050658d8afb086a2c4c4308b0f192a278c4cf8141047229b425e85e882832c4c27c866f0c5e05021b7c5f116262c6c57d886101be21a458e87931476031c4f29253048210d404284fb09f2574cb7684d314da2b0c24e92c715d60eac918831d0f6a0f52134c11315f62c4c27d84f7163e216425180df04ce2c6c445843504d228ec2f882410f62134c4a385ef13ba5bfc06387950d7a2c52134cb13163e216406f80850a7a13ec010801509f2006c29b801f04d22c3c30f85c72b521954588823f0c6a1dac536880f04a636c2134c4350946216401080150036007c64a8d7713b256a423c87eb15d5099e42c80df10f22c7413389fb24a627e44c887e1239a2c3c1b795dd048209a21b7c43304d3177c51d4267ae6e0efc317863514da052458840a981160214054826706de12dc43682691632044c7a287b10f4e17c21b7c0a901162c4c58f8b1910fe037c42a824b16350b5e0428531002a1214241881f09ce0b36056962284cf099c0424261875e0982133c3af04ce0212054cb1d014e02a443a8b1881532c7405380a911062c62054cb1d163e029c4268b1b0f261f3c4ed89911801022e58c82d7151a0b3458d843901162134442887d10e62bec58e8b1f09461e4c3e889d913c2276c4f29295120e264492995e106de2c5405484d086df1cac3f08b1b0f262134546843906de1d8437d880081170b5c1668b1b010a029c58e808b07aa0ffe38c925487ab2a3458a8021002a0b04b058aa886df02141d983bb1586202455442cd951a021408984fb002a13e400d87c5110217942e580a7147602345888b1d086e04d43e187a71e8a1e3c58f87df0fe62bac1ea84a906de2bec1ff83b315860b34c0591ca87ff029c58e87c50226204c3b3436f810a14c400a83c304da03ac242848301590b5e16b8b1b110249cc0538b1c85af13ec16d80850782044c16b80a7163a022c58a836f15f609b42228e6f09de1d8c20e881286df1e540538b1d01be0b9c1b780850782044c21a88570fa62c7c4ec89db244a3d144d6924115861ecc1698ad7250647043958aa90e321d8a16bc2e706de0214426888510fa21cc57d8b1d163e10d43c987e109461f444ec89e5252a494cb9b883105ae1cac56183ab14da190458885cd1b7628ea054c08b163a029c3c9884d110a21cc57d8b1f07361f842518aa90e2e175c56b975129c236f44ec983f252a1b7c418408b810a044c298887d0f5e1c5436280df1e8a2c7c42b8afb078609b424293212c45021604580a907fe28545118113010a1ec47a2873f0fb25b1406f43ff94261cfc04585e10bc60ffc2198435148d0ffe04283ff0ef61ebc50d477b8e7e288c3ec80df010a13ec27b877b10ae552c5a8477b9446044c0428f450fba2d521ffc7a10e7e02143bd83ff0222043c5158a47091a1f4c51889db248247021ffc77b010a0ffc5718a47021a122c53043ff8e7e1f6406f88570fca288c0898085146a0ffc52547e5810a0434500848b14151dee5118113010a1f9451287fb0ef63d123fdc7d901be1cfc42b8a288fcb28943d087d32dce276a3eeca23010a1cee27d9554829b0f6c3d9878e8117022c5078021002a006c00f97150fba021439d886102991f7606f87d990420212225c2e70042005406b8f1b0582112c30e47bb8c3e594c3e8879715b11ea6251849d15f11b1627d84f70e2a1b123d1c9a5160d1e7e29f8de28ef71ecc505474589f613e4407473f8116283a39dc08b141e021442c8a23114628a2394c00b1eb51c6e7f08b448d471e9c7a2468b8f623d12344cae305322d42327c4fb0bce1b4a0a6c7a7144902a62f08a1281170534042c085002a006c66a808701161774054864d8a7a14c4a85464995262cf456d82cf053243fa323c31d26ea2a2230ccad10e7a2d6a30bc62f0c7218d453f81491671175e15b85d68bef002c7e645e78a7e005400d8537003e0b8ca1087488baf13ec27b92488b2313ec27c83db128113963e287c71111109e5af8b35148a2b842138b28894b002c8b1449f856a1edca8940859446) (ReplayFast.packedGroup 6 0xb1c0548c2281bf058c05480df16ca176c04540df81520b1c29e85310c5211f457295e302c6168c3e6808b0b8602a429e82c70a6218a423e8ae5059a13ec27c80df14b648c411f40df81522ce44f1899f113e278448389d9252a27940b1853d058e14c4314847d15ca1e641e9808504c62d2404582cd0bba29241da8a9d08720f0c2c4853701be21d45b486550c2e431c2dd97270cd619bc53f8af70aa65904b00824d2af22b42166c2c7015214f4298862908fa2b941668481015214fc298872502e50b36042808b01060ef44e9828b06250b1e0b185d5011509b60858a6084cf295c0848a2b021e29420a4c5ed2fca05220b9c4f728921b04254416382e602a429e853102c621dc0538b2d04ce2b9423e862a84cf21dc05380a9058e02a427b808b16ca17242f18b390a42292409a806b021e1eb2130c28b24b1096e04284f706e905ce05481730cfe058a0d4c0810a41058e12f80a98f3e02a2092c3b1166d02a609280a9010a14fc01081a902c6113c1308125015206a40b1844f05ae09b20b1c26d0352058c13381250116021429e801f10f60b341ee841708260f3ca3d8dab00f2364c1c9826b001602046a88bff04b6297c0f2823d14590b3613687c50e8909b60d481250152022c29e853101be11e42ed86248353058c05480850a6e044c0d487a710f209b493d875d0ece10341d986f28353058c13381250152021429880150352037c356848307860b320d4c11309f613e40d4880e84b7296451f823b160106a60b18267024a02a404587750e76096c29e81250a6e4bb420e84230f96099c054801f08e606a411283be84b714f429b92ed083a108c3e5808504b64a8411483bf877e396212dc021002a0ed416180852c46096c1dd80d7030e018c6914163903e0ffc1f581250152021406f86ad0786058a1ffc3eb022617ba1f5c61f024a02a423c881f01bd0dd606d852084cf04940458bbb0bb6021409284b901c202a429e853102c610ac06f4163909a11e44148766824b058c04585e10912058c133808b08fe02a40928cd11042037a092c01f0bc600542ea81250f660f6c27d802109f21cec1da82c106e90ed671a808486eb0fec208949684cf122c0b141b796120e6c54d416389ee022c290808b010a020c03581b70bc602a42f085d50b9212140b18ad515ce2b6457188570f2e037c43e842682c70f4c13389d913b6278c920889f02c60dd40878a4b148e28e442b80df10fa29121bacb2f147a2bf45478b2108da1efc2518089026a037c91e887d059e193c5934163876a02240b18375026a2c821daca4b148e28e451788572d5a0a6406f85cb14810dd63d283ea84cf0ed43d282670112043c1ba889d11a5099e5258a4704ce28e21dacb2b08da594a1bac375161228e457f842f199d0dd65f98375199e292c1338a4686eb2cec59b826790ae594a12dc4f70a4106de40a82670116021400a801f06ea06dc08985e3024617541da81091ad6357c03c825b0b1d0ed60898a5e836f02140db80a904da0ed406f8cd106ea0ffc247446d965e2cac42b8afc876b02a443e85e704da0dd404280150036007c236842126665bfc3d783b50d0a559c13543b590fa02a404580850102020c32783b488db11b425cc4f70a42022a236c4fb0db609b404580850102020c2e583b5803e0054091808b0ffa008416185d50c3a061c329832d02120ed440f905686eb14fc010837501be21f423684b908ee0c9225cc3dd0a7e13ec27c85370972207c407800b0842592c1c8446d86ea037c1ee80850a6213ec00a84f92a6e1a14236837901c6203c6e98d3a88db14fc010967e86eb0f7413681b70152021429f802119a20dd405483dd04da06dc6688829109a1d9a133c53d003e06a423b853d28f613ec27c846d101e021429e801f034a096c23681a90976108c13386750451099e29f80850a7a007c0d2802104cd11b62988015015a14f4a3d801f03521fcc1368085034a096c0f181b70cc202a429f802101be334423684f104ce039a278c7750f9202a4042853f0a6e0ecc1e0875328921b140c38ddf1b923744a4a82a31a9511b629e947b09e109b63e287a7266506de29e801f036e11b40d441b7890620a4042826d0cc2022c29884f7002a02b4b1183bd289206dc0c3864101ae1482320c0852c46018c7a58f491e1e3cb479d81e5292906de27d84f71db502a600f87c70fda0534045808509ee148404080151c6a06dc31c868b02524ccc50380a90ffa18740c3832d0d1a33dc320936f23f60ed45928a4115ba2544364810f12ba4104b148f988d1b1f1c4094641830e0cb400f80150252021467b91a120ae3fcc08497850ca602947c243b58c3a00e49b7870b164a2d4454a8a41169a1b7c34683b5059e479a31cc4f7002a0f3c71f80b70df61494c13861c836f1e9c43381b68c3f1f1448288128bdf1f1440945e9810a13dc1dd83c10eb61b0424894488bcb2a6c54e8a87151e293436394248bbf2c245458ad52e7a2a922e6d2112a150ab600d801f055a51222e5c4fb09ee1ebc40f86bc8b631ebc39d44d786d2134601994be896f017419994a68953061c30e44798e362d8a22bca330e62290a227c7a3111e037a1eacb6716aa2b9c5d58a9e877f0efc5a5845715010efe1df8a730c6a29c21dfc6390c822cc21d5ca9b24fa2a1a0a6c4fb09f20532129c7b709f6))) (q (ReplayFast.packedGroup 6 0x2af423d83d486eb01dc27b94c30ae6154c8ad425180ee01fc43a80850786131437d853f09ee14dc8ac876122c244e43a9855306c24bcc2b9423f80ee01fc29e8531094e08fc1288890847f023403b807f09ee14848b086790d0a45a411f90d286df187404683b5002a4b5a17dca9f07322c320dbc08d00ee021429f853109ee008400a832d036e096c13482ad149e0ed4160832506520ecc80280ad08e205ca156c077238509a603b807f09f613dc27c8e0f1c16203a12dc07700fe14fc29884f70df61c9c05b836e836f0cb403b807f0a7e14f429884fb09ee09a4173825b05f60dd439285e905fe06dc15686c30f6a56f2156c32d0a7e14c4392807700fe21d427b8e0f05590dd612d826905ce0cb403b807f09ee005427c837485f7096c13482cf05ce0cb403b807f09ee005427c82fb06eb202c1ba90091c1e5aca1bac5b1065a0dfa17dc43905ce0cb4046807700fe213429f853109f613dc00a87250bd2148489c806b07361f544f0890705f60a2c19786c31ebe1edc056911d0bbd09a619680a7065a01dc03f853f0a6213dc13487251c160dbe70796fe85fb01dc84d4269811a01dc03f884d010a13ec27b8113076a16c42908a9d1536383c04087930f9e28bc4ed899104d21b0c3da87b7151e2a1c08783aa84d31bec03b807f109a13e40ce96b284b70cb4053c08d010a38d44bd408d8116023412d822d163201dc03f8085014e038c07585e90782112c22640a784b6029c3328b1900ee01fc589887d110221cc4428b1d16362c7c57d87e102831e4c03b807f109a0502053c53d0a62029cb878b1900ee01fc434887f04d1029e58c8077014e01fa16dc3930ec10b5e0f08d72847f01dc27b9159010a5d844b7896d115e476483b8fd501ae033c89c8f5f2c4a4aec84597b120690236046808b04b601dc03f84f722d2199433f8b12814f21f44408873110a029a092ca9b159e04761cc8b08814f01dc03f884d163e2c7458d8afb0f2608fa046c07709ee096c58c811300fe14fc29e84fb0042005400d85370cf2049404682db253a047432d82d710fe220c22288052b4645cc05382fd047a0dd41b78a5c86eb01dc03f884d06ea2b3c5688ad30fc24fe21bac53f00421cc4532836f89020c9217ecb4b167e1cc456342d78a7a14dc03b807f0cf2096c0928b19002a006c046929d023a196c27b84fb1c1e044c27c82d70b8a203c25e42d780ee13dc7078b19022646fa08ec07700fe19e458c887510de21a432885f11afa047451f823914710496092807709ee01fc33c8e0f1632044c29e85370caa171c8df412580ee01fc33c8b190a7a14c4434862309ee01dc7078b19022601fc41c812484c7154cb4f88e284b7098c12d42cd80ee01fc27b875922e50b1e03b82fe84c701dc03f853d0a6210aa12dc07709ee434a0a4c03129c904f603b84f722b1049627d92748153005400f847b0902048a045c07709ee4582044c07700fe1ec440693328107154ca5c958f0a3101de054808300ee022429e8531011613a4a8540a788ae292a044c0a9010601dc044853d0a62022c2ed950a8113044c05380a9010601dc426808509ee022c1da852100d60204131888b0f8e404c16382cd011228f45238a39148228bc5218435024a41844f08a35120e1ee4af893330d4e1f7c1b74089810a022c1da84f70a4201ac0408263010602a403b888b20260b1c16680a7011204f45848b0116062bf45458b05024a170c4ec89e113c62bfc4d68907113e5a9caf88d2b0a26590414b823d154a593c52980a51ee904f6042808b076a13dc290806b0102098c04180a900ee222c80982c7059a044c053884d04b635f41208149168e2cfc3c9813d0c91096e0418089058e13dc045852100d6029c054825b097a170c5378b25165604cc3ca964284b7020c044808b09ee1484035808501020b1c16682d70106022427b808b0a4201ac0538a9b16a22cdc5ac81351a560b3c46888d7246626b4483839b2d4e57c4b2785132c82439412d8f7485af02a40418077109a1f5a166c08b014e020c0548b0b165a2d2454e8b6514922d4c2e1824108621e5459c81352c850b1e04180a900ee162432642638152020c33f8076849b00b4946423f886a1f444fa9736830f25b44ea4163805a53f206fc5732b3653f2053c0a9010601dc32684f709f6484437d87b50152020c03b884d010a13e404585dd1c6a14842ea85db0b8601ac44588910c721f1c80992310e2e4ccc3ef80a701be28dc9fc8af481bf02a40418077109a13644f889dd11aa037c0928b471612090452341258152020c03b884d0f26031c3e884351471037e2ec8089148e253451c40a78152020c03b884d16162d245248a9d16b62bdc55d8241059e12741cd82fc810702a427d84f7004200540b182c70106022c1da80a70f6a48443618717057a11f472f40a7824a008404180df014e022c1da801502c608fc23e82c3058e14f443a85370b8619542c49185233218742a99640824b0084042808b076a00540b1823f08fa0b0c2c481ad2f2e098c30e8187014a3d0c7ba80df014e020c43a82c71106022c0b184f70b8604943c9852100d6177442685890aaa1994a7e8b31147e00dc6664083815214fc298808b047e11f4126871f0902005401082c5010a05cc0419626849b058c11f80a9090214fc29884fb09ee1c94908423f8a7a) (q (ReplayFast.packedGroup 6 0x5200fc2fd0029006e03b807f0036207c00a401b803614c400a807700fe21d443b87c70a7a13ec27b8e0b003e1b4c41b933304ce188a00fc10f00ee01fc00d887516ad006e046808509ee06a400a807700fe13ec00d86d30eaa193a00dc0150df6043c03b807f109a2d645ad8b5d14861e4c3f082a9018d005603b807f0a7a14c427d84f7011600542d885cc802b029c045808d010a01dc27b813d0a42020400a801f0f92044c00d8021091a048c044810920690086045813d0f92006c39e853f00424ce40a6401b821e022c04683b500ee13dc8b8813d0a4201fc27d86d30eb2050400d80a904761862054c0a9021e022c04683b500ee13dc8b8813d0a4201fc27d86d30eb2050439590130e7a21341dc957b00ee01fc426812515a62b0425195e0824b01dc03f884d05f61f84af640a9821e022c04683b500ee13dc8b8813d0a4201fc27d86d30eb2050439e81248037029c046808509ee1484040801500ee0ed4010801b1536120423d80a9047e0b0c34490168037022c03b807f110a023409e84fb0da61cac80983b5021e213400d8b530c322a745b48b49095a5d4c30b88348037023404284f70a42020403b807f076a21343c9801b0fa2031c21c8a2e8037022c03b807f110a029c09e873d002a007c00d808d284202141da84f70a4213ec36982c9010201ac20f872b20260dfc4f1889f13b24a5403b807f109a13e43f095e1105e57b41fe84050c5e2b1c51981650b8218d411e84811825029e045813d0e7a023408783b500ee13dc8b8852100fe13ec369875902820b243959013109a029c839937715062a8455e8aaf10fe12b4ba996451575050603b808509ee008489991350aa615cc4b7896d115e2574b1485191f82000406a80cf21863d4c95d95c32fd24094a1a90f6827b01dc27b808b010a043c09e8ab10776050489991350aa60c342b98ed112da2574b1485191f82000406790b71ea505060878141011601dc03f853d0a6205cc4428629027a12045584173821e0504042808b027a2ac41dd808d076a2a5c5828399159605cc3a0876082e7043c5828b5b16b2023403b807f16ba222c25185e31486491c04685e31486021455883bb00ee13dc52e80a504ca239c53b8235219e4334b918f3c82830504045413d811a0ed454b807709ee45c4089807f09f6008400a84f9065a029c1608b4d052e1c0c6e2880f16b5022e045807700fe13ec27b81b712f60ab409e8e0f02e6129c369864f106e05320dbc3b5011904f60878b56823b139c448408b81160474196810f00ee13dc09e85531ebe27545e990b6823b01dc27b9159011a13dc2908553021e01dc04284f7019e3f549ad9628821f01dc27b811d22e209a408781b7011a01dc03f884d09f613dc1298ab91576096c24f87930f6e2a0c29086c3059e10e4ba8806b0516497a129c07700fe13dc12987550eb645cc17f916104c20d1430e426180ee021427b8015298625bc45797031ebe0294a654253821e14c429f826904a61c7a087c261035a06dc03b808509ee043c052916122b25c8c7af4251804e4a8c703410f821e047403b84f722e2023404284f7002a007c12d83b50a42512404095130f6a04a2087c261035a06dc0468077010a13dc13683b504a2148481a80a501022a8c12d94491462544c0878cae84db047415642678a7e14c43d887b50e3d0426084826684c3047427b807722e213dc03b8e0b00fe383cb7f853109f6601a11fcae304da291a08ec11d011a1bec05384f709f6484400f8491002a02142908081025208fc0d680a504a301dc27b916122b240d4b3a8f5e847f1b240db823f023a02342d8807700fe1bec27b84fb2422007c2488015010a1484040812904a21b0414583b5109a1794130903524b20424528426180ee01fc4268b6516122b8c5958a610862509211fc6fb023a2d7c0db8ab70bae2b8403b807f109a13dc13086c084772a741cc8b0a823b09a408e414180ee25e208ec08d00ee01fc426836f047e0ed41cd8141059a0b1c08e82b705b602341da828b0df606dc21a823b13b226b449a831d153a2a0c3238a84863b27345a98ac9155e4dd418e8af0856f0dbc0a0808d076a06dc03b807f109a2d4454d8b6515721a944e68689135e11bc4c8975b15e9047615b811d15350ade03b807f109a0adc16dcb03174a2a2a15bc2d300ee01fc4268399086a2a54a8b9859250505061cd808d047e0ed40db807700fe21340a083610e620b6c55c8aa515764ddc15b42db86c202341da807700fe213429f853d0a620084195846f08ea0f544398628828302341b7823f07621b7c395839b076a06dc0a0882b05b61cdc2ee83ab06e90ec603b84f70aae15748aa43ab80ee13dc4e089c5115e25ccae194c3068e3d6a1bac28b0df601dc03f884d15062ae45578abb155610e411d86a5179e276a16dc07700fe21cc04683b505161bec42682db15062ae45528abb155a28c421c823b048227943eb925305e2135216dc0850df60eec3b0423b80ee01fc42684cf09421f420a0c39b011a0ed40db807700fe213444585e302822af454f83d5161a2d9c5aa8a4b0862121c23787a92ea629944f2823b2e850506395839b06de08fc37d81b705b6022c124872b00ee021427b837512de4a7cc34814107760d1c7a941418fc22ae40a08aa487371b2411f81b704a10dfe03b807f109a) (ReplayFast.packedGroup 6 0x45b40e69311211d11f678393bd22e511e69e385a1205a37d435786b503ba39b2237d6eb259d0f5e1eb846da972115e4b7895308890f5e2a9866507ae15ca227c02b00b2154c94280832972055c4b7896d12e20f5c4a9895d11525ed4b4b95ff00e21aa44d9444d9d264ef47ea444b9046500a222c82906be3a740f0802529b910e62a6882903c25ca221ac33b08ba5b1a218d325211510be2df865e884f44e49fa8fd4883f07bc4ea41cb9a7a072c074921288331f043e185148823159cb2692ec83df01749cf802b012a154c27a896d12e247644ae812511524774b6e81ef2f1e57fcb2487c105a60bcc49989b5131a16e43b8857f261e1b3a203c1570881101602c802d250a5e3c03892290a0508fe02e94c312da572c8ec823f2ac10ffe2a7835701a6523a1f5c05d273e27541ebc02d00b2154c4b7896d12e2254c4ae88a92d2e140caff979129aa1aa44a443d592223f5209bc13711250ad628f804105690dfe2b3837e815b02b486e43d38ace0eaa15ac5a902fa143c04791c7056a04a21e7c1e306c24cd2030c6b3271a0eaa00ac01500c10f1e00a90b287870054a1143c1802a355205dc01501750efe00a969c85ab005416a43bd802a47da1dcc01529bd0ed600a8e4887630054ab543ab802a4c621d3c01525990e6e00a95c686ff0054aa04375802a53e21b8c01523e10c7e00a91f884db00542a14023802a008a056c26d015a4ef475e426d863e09b41b8831f04da434c97b833321910dc60c890d286df20a418e431fa1e209b441490d3063b0c7419692f6863b320c68342ffa90a22b217ec0151a0509b61368f42852f58e4a31426d8a9a0a5cc18826c85f71d6426f42c38ab20b0a14bc29701ba09b2175d80717be203493a8624852f0a5c98380e885bb0da4ae542db80725eda166d1d928c50b2600a9223050660341c28bed1aaa36e2163c329097e0b72161d2b7056f56642b94297a7ea0a5a154c0150a9247dc30186052a864f1a09fc0152d8615acaaf805f007651749c8920d1a060894207813f281d0a5e14b810905521bec00590d2855b00542a695210ad2180418f935285530a5c154804728be43c2154c26d122233dc86a4297819e09b60568ebc84d34b940cdc0192bf905061d39698815b43742a980ad005605040cd8f4304b70cd4bf4419b815a09a46d98db703360e4c12d81731f6109a605681410492218c7a190d304cf011cb84424186a6505462b418b8f925e9a0a0d0f1048202b486e81411e863ec4bbd88af25ea062c9f34141833605048798d3f05be15420bbc95f02ee258a0c5c0930056016427a89d52d9625b44ba828d23b2226cab080ed031632c483242418482385487842618ace1804339969e848343c400a854d015a00ac0cd90dd06ae099c13090ab288e1ba43ab8d031b3a204434d824121a509862a982610ae5099e12d8fb084cb00ac4b7896d12e2254c45485030a0201c414781ec8483140ca05895105ce0904b8f87472c6e0f1a130c095005601642a984f512de25b44b8895323b2257409288a923ba5584bc795ff00e20b4c25581390f820bcc2038933131626d4130872f125615fc31e85b884c3435c4e6850284bf18dcaff4253828243ca0a6c5870b42313440a862a815b18740cd95e5015a066c86e89d512e222a44b691d9061a1f042a98f431b6643cc01390b7054658447d840ada1ba066c30e814d009a5ae41a78549015a0e4c18687c103ba27544b691d91b663ec480791dd04a6558212dd3f50335094e014823e848301648ec895d17ee39d4bc7423f861a0b4cb65928d086e266a0a6d0d3029a066c30e8f4300c605044be423b8c0220642b392ec829b437430e90d3005a053211ac5532f6e53f44ea830d2d961a1c3d08971059e22a44c784372f21066e0cd90c8836f1804ad3419ba1ba5dbc86e819b036e3d0a0cdc027033506deb83861c83534f2430e419daf6e53f43d09474829b154c0a696ca8337051485b4021802a151ca2390ab070215ac69f91f728ca1fbc9229543083e103420c860f004105ce029855900560baa0b2c19b0ae5053617392d52f6d050615190dc827b0354aca412587ae0f644494123802a48da087c14500f902a60ee95a50c0e02a2084c3472409031e89b800b1f8d02a600a80f7008606949aa822927b6508a053c48919310236b1988ac81175664a8f4089ab1a0952042c6072ef1020600a954f1a0648fa03fc91506e101de00a937f265e211a010c2251851007e22e81c12f920caa00dc325243a527a00ac07709ee382c00a807712ed005600a808d0bb6178412f4015811a021400f801b00ee01fc04488890b9213dc04085310a7e005438f85d500421f24b69883726661e442f1852100d621342c884268113020400a807700fe13ec3aa86d2810b020400f801b00ee01fc44890131115020600f801b021e023403b807f109a021427b8b5916b62c143c9843501122cfc29087d100d602044f18a43113e09043f88d2b14ee12f45994089821e2d6400d8b05086a007c5ad8793002a1bec03b807f109a02244398b5d0fa21f841544089821e2d6400d8b05086a007c5ad8793002a1bec03b807f109a14fc298871f09ca1f444ed8991011206742c84089821e2d6400d8b05086a01dc03f884d003e2d6c3c9808d0bc6290c2e48b330fa2276c9368adf0eda17545934021920a)))) (q (q (ReplayFast.packedGroup 6 0x2b4a5782b72ac1071605680cf070e1bec2a6861d07aa5bc40e28491089a15ac14a8047277a1684a418ea32ec225bc46f95511d620734303862b04da1bc4a944295abea3b8a0e2d6f12ede109c0238c5706a611b48a688a9306904fe30083aa819f02b4067813f038a0a5482b861d006a0a6c9de85a11e0a54ec0ab90ad088256ac33991ac853701741ea916b20ee22f445494d5093d0a5617e8295092241dc45d88df0536551ca918ea32aa23ac214dc0af1d3a00ec0748b98852b0bf403c93bf22d2414c72c80470b4256fc357953b0d6a4e3485381cd0529071639581c5053610e4041429b80ba4e7c89381ef8c02159c3398262838b01749cf872b05fa187404186691b3646c209fc0cf263a0174056939f294646b2067c13f038a12a406783ff090d033e03c844d019e34241548ee2838b02b430e813f03de071414d93f51fe50a6e17e83ff1f32548c7f593111f4d071602c80ad0c3a04fc0f781c5229e45c42d098110535071603580ad00f20bf40e280e91faa3fac7cc9213262207347d341c585fa071433284a083df10a41ec81dd089a4d3c0f743d980b20f62214c1dd2412010c06992bf1fe50f6698e80ad2946453c14dd1ad0cca11ba0e2ce59055245a209fc0ad0c3a01e40e2829b027e129c2a682fd2a8e0f6209fc13f07d7002c7f9413f8a9a0bf46ec83d8819f033c09f43d99d463a4c77f83bd2ec2181c4b78eb111be55421eac54d055b1bd41cd429b8e56113c3348665055a0f5414d92a127610f5617e83ff09123fc2156c72b089e199402c82ad05fa0f5445394d523da40aa1eac03912a65a5c28185890d3610a2156c00b0537128c7cd41c5815a169402181dd263a07140f7934f29963fca0f7c04329963c120e2c72b089e198433486650c4e2ea48d6416585861b7c2a994c312e627149b48863005a5e5411f4081810202b41ea816500ba4e7c30e841f038a1684c088490838b02b40b281c50c3a07bc20f854d1dc654d424541ef8dbe017404a84f506620da495b96cf25025b6445d88c105361a7c352828f0f7e4a7c0dc891b001a61a43f497a507b216020e2c61d08fa01740f7939f30ba352433081c50b4246bcad5931d215e54ec82c41c5a2da45e430082d682cb02b41f5861d097205940e293bd1dae0a8c22641c58a9a071415695351f810ab6151848a838b3b5c1518e8e82cb0fac30e85530662071402385a129061a6c0b241c5815a0fac30e84b90662071436f855309ea40d425d852d089a3b8c1568490897711347718ddb211507162d281c5097a025c25d93bd1d6112f60ee86df0a9a154c27a95b90cc215d44b7929f037217cc96444bb9f464d3c75644b9aede516c25c82a327463e6225cd02d13aa25bc94f86df0b4a56940e292c9065a17cc36681b90d36025c9f2907887d711f430e976f22a24fd47fa43d581020e1e53c861c810302b41ea808107d646d430e8387093f4c1c782438780ba154c45c802b229e4e8c82b953b29aa055c45388a92b42232c4b881e30aee08cc85681cd070e11043308607264645aa1c3c1cd0c0219ccad5838703490fae1ea80ad236a153424f84bb2a6a0fac01c805d273e3c043008673097219a416b8f0c89735254a5c81e512de12e475944bb87aa46d4161914e8973254ca09449f858601749cf854d224e440498e9021093e54d4765449f806e0b0c11a42d78a9a0b5a21cc5532c82275416d8e2d12d902061ea80ad00f2020421c849f2a8e12247718f09178e3ac4c2e95991bb9127e057834b2bee4ebc7714439815a01749cf849f2a8e10e477f449f815a01749cf861d0a9a12e416186ef06960b6c34d84390e4e127c76a44b9869657dc783408380ba4e7c01c94952972020c0f5896f12da254c8ec895d0a02140c8ee8ded0d42050616989cb249e1b3a040c3d5015e15342a980ad00f2187401583eb02820d5c24495a50dde02040238bc70cba50a4a1884390d5e15b4a5783bf2b424e340ab8d7481031bbc1ab95a500ba154c81a94d502ae229445484412b422fd44ae897103c60d846f6985d0aee0c9c2da916f0cc2020432c414180d602bc074814111724ebc89c414180ba454496788a523b247741b08140895b0a8c00543d5868e0f52254cf05277a45c21eac3d50c3a153405684a91fe65484782805927ea12b40238c56895b153489d846f0cd219948bb957d22d512a61ea84a79bae3fca251c03900b253540ab88a7250a254c332969714323fb2250d6eb08d90b6e2a982da890f551c74944798a9a0f5e300856904d90f562a680ad00f20d2c30e83d707aa2074243844d12223b8c6848478890f15341a5881d00f21224ad2843908da22a44b885770cca45a472c84798b42338ca85446d80b247b4a6a902c87ab0f5c2368479277a0f5223cc4a106961bbc3b2971688db0f5c1a595a5015a01e402c8439090e11b423786690cca46c2236c0590aa6454cc2e896d12e2257445495ff29aa16d423c902487af0d2c377854d0aa600e41eb881d232e1c9a1ebc0ad07ae10e423686690cca3fc44888f0289434fd4749449f86961534a9095cd0ada18541df44398ce610e2110c423083a088497744919dfe4ef48b4448b9dae4ef489c44898cfe20742a683570eb65fd439288870b66188a243c3572b4a016424382a31f325354454897129a1121e7fa95a50a9a034c89680ab2072) (q (ReplayFast.packedGroup 6 0x379c6f2913d0ae65b2c11f896f001a0a3414786cc830f05cc25180ad03ae0b44007854d02ca29e4990910282e75c1c39584a3015a075c007890b05a215340c38de71bca05cc87b44a9809e10aa0c3c18714f243f46e096f2894f1bc46c444a3815a075c9d0800f05a215342548ed087cb02b40eb854d1b06003c25c42d185a20e36116811685a302b41689215001e453c715921527424eba168c0ad05a2075c9d0800f0a9a5bc41458d8f299a3b64817913b005208d2168c0ad001e4ecc16883e5071a003cbc08fc887cb03bc9d08097001e13d402e83e51db24404267913a87cb5c2400983472742003c28a86ef23ea44dc768832908a22f22168c00f27665bc4168902f07ca5e047c943e5801e5bc481791f5088a5474815438dac063f2a168d037298e409213ec1e12735059e9de8f04801f003c08bc0992e0e020a007c54d03ae045c00793212ede5bc47fe8029197d003e08b800f1c56154c168857312e222a40eb93a10a9a5bc40a981672642137a0b3c2d1022e054c2a9857312da2574aff85b52ede01648ec81d70a9a5bc416e956119da078c9909023274e407208bc00f27423ac40eb854d264215349d081d71c56197419680472de23a4c04b85530ae625b44ae91d912e6246c4b788fb119625d427a805d2b960b74ab096291bda518c1b1836703c607d42da816701de045c76693a71d8d045e3e08035112653fc13e86cf136a24cc1f282ef000a0e8c34d84330a22162408b41679d4e4e9c750400f85a2075c9d0854d001e059c99080590aa615cc4b888a90df60e4c278800b005a13ec03882dd11b9059e00782d103ae4e842a68ead0a4a4c84755400f85a2075c9d0822d0a9a5bc400781532642059a0a9d76f02a5059e2a9857312e222a425184d8801f025c2a982d10ae625b437d81d727420e4c2a696f109ea4c841c68167090e4be4b7480d10016003c77092c50bf258cc77241678aa615cc4b6895d23b2017416e95611bda518c0f185b502ce129c770416780ba0b742928166871b135474d42d185a242b41c682d127420e4c25e8eb3211a002c7d482c3289d12f6168851521150b4628782d0871b38ac9d08393275d0b460eb854d26420e4c1c682d1001645c2168c38d05a245c49d0854d0a3214c47df82c3097a44c415691268a6300dcbb64519806e3a541618f0b0dea0e6c78081f92a3a525428086630b122fac786438daf02075c9d094cb004a0e3428a8fb52eda3a3a28ac45713a90e361a581d72996004c3778cca85a3075c2a6932107265bc4168838d001640da1c6d78105a35bc47cc93a12de20e341688ea5204222e482e42d18dde0b421c6d3a10a9a5bc42a986f507360b4475290372042415401682f118610b460eb93a12de2532c1a58013064a0d848ee88bb117a254c454844509b1054e014805901de025c2a984f513aa25bc4b68971061a00344ae88a92bfe01bc0a9868f05a2025c27a838d118e26244da86cf0dbe06e442085fb0b71144e1b094768a1f075430844fb9f3e5dbc74444f9aede3a3a27bc6e1223113c6756976f20d1137e7c891ed1d0d136680b91ed1d35059e2a9803701de017404b84f513aa572cbdb94fd12de25b41b1869d1c5a00348ec895d292a231ca318ded131a059a26ace990a4a3a5a267c26513a912f6077802d052e54740fc9697021a58ba25dc52117190a5e02e829689735bc48164243a682090a0c3cced23b2061a254ca7926423b02237c66308dd129e9d38ee4894700b402c855313aa5b2ca7e97b712da25c417a87a112ba22a4aff863f17a112869908fbe893f0bf48a6448b9f963a548f68fbe89133a340058ed0890f3a3c2928e8a88db182c136444189fe3c5221fc6f52d2510e601f8283130a542400a937c85370a6c7b0423b8476002a20fc02d2f690e1e2b583aa810702b414a82a901060e1c37d861d08525dbc7ab8439083e3c5221cc61d010610a40158f5f0b4234ec2a984f500f215ac1c084051efa1994bb0928512da053c0ab895d12ce3ca4bc7804b26a21b2479a81e90bf25f6432286dd30a510162d085452a5e368c3789529290600444f643d98ad604fe2a2813e870f020c03c861d070e3e1478a86e9085200ac17e8f7d2d4a0bc4b048f56870f3e1469d8f5f0a960bf421483bd1efa180c30286072a863cd49f293111e51020e1c3808284770e4c202408380f23e1430e854b0106198433486651f123df43aa823a810700e42a58d351a721cac2a984f52972020c227896f12da3c5474088df12a6259c1de83d90a0614042f986071efa1aa43508f3503d25544c2a86430fce19121ecc2fd19ed0aa614a80ad05520f6430e8439083e10a221cc3d91f0e187478a80f308525dbc7ab43d987b2218c30e43d994f23d3a154c2951f0a0a541ec82a9015a3d7c2d0854b277e3df41ffc8292a5d0f661548295015a3e1402e939f1efa01e430e8f8705860b6c34d8d3b1eae19cc9488f890cd252540f292ab1e690ade30382b685530f6414a82a90c3a0a541ff8f1488533d7c213d3bd1d010ffe14a8f8705463d5c0568f5f1efa4ef43328e8100b211ba1ecc2951e2a0a5414d861d05b60f5634d83538dde0d2498f42b7839e10fa154cf15076a3e1214dc4ad1f150a560678080838b1ba4a2c40cf815a033c1c381c5015e01741ea82950536072e9de81ca85374e7c8b442958aa6) (ReplayFast.packedGroup 6 0xc149f28ea28433069408b816700f202b401893bd0b420d3c7318ff31e0a0a8cac991b520ae012c20291ad0cca35ec942872d2159059e05685531faa035c1518ee322e60c848b8854b077a0bf430391691af6422a08bc117051a059a08bc1670a9600c40d290b7065a138c08b81d923ea20a48b9829d22d25fdc8ba975d249632e20b3c031034a096c0b384a3065a0cd410c8ff31cc6138c1588e5d1cc208b4149416789460cd40b3425b8062154c12d91708527154c4ea96cb13ae4a344b680c123b239da10cc0d900625b2c1738218834b003c1498f570c3a0bbc1b781a485df06944e8914f05270a4c30e42db81de0a5a149c4bd034a1494149800f289e3a040d282db0d3627544b684bd0a4a0a4c04182ef06a60cb44ae91d9001e3e2c168805d23ba55846f6836103c616d408093a71e6e518c7bf42ef834a27544b6895d23b225cc48d8553007253f42c482db0d421a6c25e85250526020c00784f509aa025402e91dd2ac258a46f6812506c60d9c3e086cf027226d449982ef0746132c1a98beb1f19135625e82930106003c7c394b31e2912f600782932ede3a0400781a50526149416182d10aa615cc4b788df007253f42c4872b01063c54a5b80d51efa12f47c487650cc61a045dc44bd8a9620743418bb7098e189c3118f351e5206b429c85f301de555c98142d180163c5a0cec55313aa25b48ec895d23ba58a41b1819c8527154c0d280332c2e5fa20d2c00f05a23d5c16881a522a2187426f84bd052615141688df30b4213540568df5229a3b5ca979593049240b48a793e50b32571226fc61d09be02b40188b950cca12f414982d10b423b5c8409593250a40b40a7804b26a1137e26a861c89b318c449544d585260b442d08681049234648a744bda77a0a4e168913881e358cca7198690fc61a7c35283e501e20a4a25cc53908550f962bd8e4485a30b441f2861c894700c485b449f856e0302245d767018106e636f83330126154c02e92b706d24a0445d88c12db230dc457929f0372246c2ba809f30d21fa41cf970b10a21e6c6bc42d1801e3d7c30e93bd001e0b42243c00f1f0d11dea1597de871b17e4604918927c5086e0178080834b06942a9838d08ee187489c8fd50062521cb81832f0ad622bc4b78487015a5d848b4867305fa45c46cb866922ea086c4a781e30916041481a448ba11645c489c9703115a475445a89bd065e00c47068e0928de14ac2fe85fb25a64e3c38344879dc650e4a5b930301aa422c24881e302b24f8c81a4477871a06942a9861d006215149de83e51be637d47e48ed7069e453c17e83bd229a181c30286032102550c9f2855b20590f960188553079f0cbcbf443bf8aa60e3e0138080871b069400780831e2a18747ab8f5f0ade0b46bb78e80851b1a0429341a58c3a0174168828d2272521cb8188ad23b255840f1838d22e20bf4248907728c60694056438da272521cb8188ad23b21bd4ab081e30aa601748f5836112ba22d448d8ee3065e00c439586fb1b2e19841c684910c02159c32b8e12871b19848ec956103c6154c02e91eb06c612ac7068e09018e41dca3182ef015a422c1d181810386505a146c2d10c3a0174057800f277a03941c6828d229e127c9de8ed7273e02b4bb381592102474c816428da77a521cb818f05115a4764ab082fd092207e483b828d1d610e3630e82d1069f154c190c3212b850b4630e800f08523d5c0158cbe855322b414ac56700ba47644ae91eb2ac20d840f1874d27fa4e9a146d767015906fe334907e834f00c4197907e834b5b94845417380ba47644ae91eb079e55820b1c0270aa65b244ea97e912da0e54b1e40c792ba017427a86330c6e07f4a9684f70a3902ce0078e8081030cccbf4400f810202cc022800e8167026406380b2822f20a485540cfa82a54da063c09903ae020a059c08327760202007c34f302e003a040c00f010202b4c0c8172810302cc040800f037e3f22040c00f039a031c9d080cf0a9a4c8404040c7801e07342a69321019e003c04c80c7055206fc0d340c7822e033c0078099018e06fc1544117801e07342a69321019e026408b8e2b0551045e9de8116819f003c0e6854d2642058c9d080ce82c7003c0b181bf019d058e0d280c7016615340078607039a026404186810c4a162400781cd0aa6532c01294fd1fa9031e059800f039a181c2a696f101320a3406385890c4a1a0404140c7818e3f5c24580372889031e2a980c7090e058c7da41a5a77a003c0e692130c0e15340d2838701d106960d2800e851b3a1cbb78f90834f0734303834b077e4b04bc5856c822f003c0e68607022d06960e693d28167153400781cd2642003c0e686070aa601742b9896d23b202cc0f181a500225be40d380990106153434084770c51061e4b086351bd9045e90993cf01d1031e29284f8801f031c022800f275a045a063c2952766003e00780c7210105ce1168294818f0e342a680ad03ae360c0078173018e02b47158fc8818f05cc1f280ad27420b4437d8097001e154c2448029030e0a342fc80c7264e5ba42c494fd1f810a3637d84f5051a617c2fb428d89ea44f4c0989d4830f05cc056800f05a2075c4859707030e37a47e080d1071e15ac9c8868109c1061e37d800b14f23eca0b9c0ad0a1e01741f280ef05a2025c007855309ea128c0148173030e))) (q (ReplayFast.packedGroup 6 0x184116800f0a4203ac5d687650cfe2e9c3328f7c851f0be42a9816700c208b403c8021001e0d3c40e835b02a65f1c37686eb2b7a16241479274869f1d94414872085f300840078c8a85a3059c243425b8a965e820f7c16700c208b400781ef0df63e1c78a84ad1ebd07be007816700c208b403c8f150ce6180414d85690a96112c976826d294a0be42ca967a82cf0184007825b069e003c69d825b004207bc9e88061045a01e42a981671f124a944b691d912ba37746f68f350b6a0b4212dc00f088200820f7c1ef04b6003c030834f80ba4e7c7be423b92de25b44b8895312ba22a411d430d8cfe2ee20f7c1ef04b70084af2825a85933ca4a2d8e8084b7003c78a82c9001e096a168c6010a8a0dd42cd96828593008400786e91916054a10cc74324450726024854b0c0e072498283bd26aa08a414183c2834b5acc0a9c35b263d03c615181a481675794010406180c20084af280b280c3003c0308f56818f3c740fc8f2680c302b40598153043201844ea896d23b255840f1895d1bda16d49d3800f1efa27544b6895d1bda1f0c8ec956103c658a44b7805d2b960d8c04a800f0aa613d4a3185b70c7a24b469a8f35062e4c1462097b680c308640a9805d015e0184059872b015a008400785531a4a34a434080f100d6275407295cb12e625b44b8836106c60d9c48d91d912ba22a437a92db243a55846f6832d03c616d418693a705ea0e647ae80c717422e0c5dc8875247d086600782191f090a4e0078f5e8433054c16889d482a7054c37d8061001e0a4a0a9c21902a6003c03080b30e56513c7af41c58a961d540e2415382a602dc05980ad0042003c1a7428facae346a0b7c68130e635c42d2881d10460fcc93d85ec82a7003c01080b300c205bc164406180c2054c05980ad13aa25b48ec956103c625746f685b5274e003c7be89d512da476467680ad001e0a3a0a9c4fd01e1018603082f3001e3c5405980ad0f065d9c3408021001e34ec7ab8f352602054c79440618166151401093d1009a003c9de85a119d633a473c94830ad601821a7cd3b12ca3c52190cd872b950c36039936107450bce010800f27923e12177cd8500410b464b691d923ba0d84911802085930b447b042939e2a096e0058f5e847f00fc1a282c882df51e473c40b3801e3e1c05980ad001e096c1498f150042096c00783931f0a05bc740830901c20174ae583610672318c1e4416f801e34d469c8021051605bc11f81651efa00a47af91151e510a4e007855301ae3e1474086df13aa0a4c4b7896d12e23d7c290895312ba22a4b4b95ff0bd65e4212dc00f05de096c7ab42ef801e002c7c28f5f0dbe10a4149c00f0aa613d44ea896d12ba57fc2da93c31efa2104147d7671e6904f60078f148167121c05980ad027a0084007825f06a2322c740973f0302038497442778d721bfa12fc21904b7003c1618f1484ab322c9b14219801e3d5a0ffc6ed08d905fe3758284816702cc056800f1f0e04f6007802100d64f247af85210d0200b42a994c329fa25b44b8858912ba22a4aff93992f2102ce05680b30df602dc06b800f1eae34ec06a802100be05fc01f81810d02021c4ea82e7060625cc95c891b027a09dc1b083a083fb1bbc1a496a0834b3a0c06b8f1882cf253c0db81e30b6a44acab0410781c2041a0b0c67f29ed041e3ab837b067e4e4c9b683cb05be136c2768f9d0e96159c3fc8846810749143a940218042020c083861d001e05840b38f5e82c300840418107026f180433b81d92645041e09b806b02c214840108083034a003c116861d1efa3d7c0838f1501b2284402c84f502b2133c79441618042003c7be8161015e04dc30e802b00b2020c0d285530b425d9c3408f3528c607e445e95a112c2053caff85b50bda076471884e317d609cc958923482c3008400781611e29066e7c3817783364b9a0b0c0210106069406c800f09ea05841348f8682c31684bb386811e6a025c2fc985f1a323e12098c379067e1bbc99b4107812a00ac02c855309ea5474281810723b22574092817723ba5584b4795ff297207fc0fe87c105a618f44b78971125a22a4397807125060bcca2541078056547428196970f42025402c84f5114a5e4403882f3051e341c0068131020e15f40b04177a3b2257412f956082df02542a984f5061a27544b691d912ba4774ab095ff0e5e18dc31e9596826f008400781371d01059e53c91f51f0904de0d2802111d6020a078c00f0851008630e81a50042018c01980930aa613d4078807502ce0164a4e81772b62113cac98517115e254c332961907ce50dc3548291026e2292078c0ad02ce00840d280f100c5059e0d280210322374c1b78f048043008430e41178cae1d32078c0d909c6404417396c88043069408b80ad004205bc078803129ce4ef4758834f056e3c12078c03129ce422c303816f1dc601742a984f52f6240d40da92bb187a5394457916903c625bc07891710a960ee48b98255024645d2078d2bb115e25bc45888cd116a26f48b488ad036a38347048093066a4a940789175129e45ca010c117034a08640b38079015a096cac984a3065a0a4c15182ef0ad61d5c374964b00410bbe82c8e6b0d550a4e6ab86ab1f31096e9de854500f202b42a9844d1a120a8c23e856b07021d5c17e83bd2aee124430386050c0620ac3328eb12a86) (q (ReplayFast.packedGroup 6 0x35bc6b5878e835306a40f9c00f22c107bea3c8ec4833f433ca78915e833b08fc883418f805e06d4a2894f082c7003c82541519dea30f475d413d801e451a09ad4790c3902ce24681f280ff5514136406f9dee4e0c8a34061801e3dd2010cfe5001f01fc03785530166003c09e806100de0084b6482e702a204d4056415180de01844eb813d004206c444a8f98827b01bc2a980b300c201bc09e83bf00420544056816313ae03044d58fc882c70184037813d077e40b20a8c06100de04f41df9593205905360e98179009a15142d793410d020acc9e683c7189904f603f813d20ae003e03780612b2602b4007848b13ad04f600793c9004104d60cf8f98816759cc11a857280ff018403780270042154c4eb85732fd206b44b8832d182101be03780af00c204d4172800f027a008403f896d016647644ae91dd1bda0d842da828306724f6447285410dee3424a80859f291101fe03f813d30d502ce09a806f004202cc19c81ee826b01fc037805d027a04d416e8ed6826b04f4783407f93aa01bc4b691d923ba0d84177406f827a3a4c03f813d30d60084037807f12de22bc09a80d909c6488403080b3005e097c04d4135801e15141c98207027a018401080ad05464aec6888ea7257a4f9486581df0d66178c6c440b3827a3a8a03fc0b300df59cc037806100fe04d404e9583000205340a8802107ea35c40564151801e04f4030802103621184758414d827a00842a984f51d0e27544b6895d0a2e16d40a68341261626ac7538eb10dbe21049e18ea0829b04f46788cef035a003c0308021015a06c475885450c0e053209ac13d00c20ccc76b407f80de04f4030855305263b5a037c00f027a00849e48f04801f063c037800f046a2752037c061031e058c1df802700b2024c010828b0aa613d445688b1115e2574454896f2bfe5a3c971806f298615c421b82cf026a0bdc48089ad244e1b3c3b886e109b216e2007c553273a003c0108061027a063c03f816327ce4bd402c92e305ce009c037814f033a0cb40d684e302a2067c6a78f9505620302007c00f0042018409e818f00fe058c9f392f500b24b8c173802700de053c0ce832d035a02b4ac9815105920a8c7ca419d835a0efc02c828f1f82098ca36819c846b018497a802700b2024c010828b0aa613d44b6897123b2257409288a9083258420b1d67302c50596376927482c7058c03f917082c7154c9ce818f00c24bd419693e7035a00840a8807f00c2127c81a407f831e058c11a816500fd08d60308163032209da0b1c18f0476018401380210516058c11a423b80c2063c0138021051608ec1c9823483df0184017896f12da22bc8ec809b23ba06b40608361190d06e6271828306f25e340cf93672cfe0c1c29d8b9a831f06e414d81ef00c25e1419680af00c62f940d6805d027a024c27a89d500fe25b416e91d91db24774ab0985f06c2063c6438eb080ff018401980210516154c4ea94fd2f8625b43d091d912ba4774ab0962909560b4ca3a9283010201fa14dc061027a154c0f782d900660a6c04084888537002c74a42639d360efc81241b99dc604f69de826305860be41798061027a06e40c8829a85e70b0c17980ad05f306e4070805d00420c2466984ea85e70b0c02e8061027a06e40c88553206a00bca7294e703c64b8484542c38372003caac428f865a606a0dcc1b904c71a6401041b9a77a0b0c89c813d00c20a3c0dc82c304c6008417980c1087e45ca179c2c320690b26056891f036a10fc81c42c3851e0174131813d004201842a98033010240b40608cd32a110a6eaf580ac84ef154c13b42938666395a131c13d04c60a3e09e80610aa609dc89c821b206909de37d803300160204419426380c22f9489c90350666098a09ed3bd00c209dc09e80d702cf018c8b8413da77a09dc0b3914f058604f213bc0210d32059c0108293051e09dc010872b01ae0c2401f8061053606d406080ad0c0e0384a2080172f1615b418f428f80420a4c14793c920690a4e01092f100c20a4c24f82c885a31a0495542c982ce40d43958061063a20743b280610066154cbf497c3065a1a6cbba429380c20a4c0178061013622bc4b794c302cd0a6e0108061001e556414d802f05fe026a14dd03517ca5562149d035293601820b3c29b02ce0a4c8da429b8166059a149c02125e202cc8b9828f9ba601820b3d3bd02cd097e0da819d818226ac056416782ce45c40b380b7004245cc374819d04be02b2131c061005e42da12fce0f0a9620a40ec81530d6e1ac49c6941a833b0084a3c8fd500ba383c03082fd22d230f40ce4167847607bc0b3914e847704f40f7c36f00c10726374854b06e207220cec23f2069059e030803300420a2c0ce413d87d645c2078cc8b0dfd01860b3806101e201749cf8021001e3df4ae586010ce604f20b3c2d101e202bc12f413d84c60d848ef40f1801e3c54007816701e20184116829a81e30b4409e86df001e059c37d80f10a8a0184116802109ea4ef42d080eb18921d845d9869b2da6287ca618bbf30be25bc1648d351a721b2c94f81030e0a0dcc3fe930d1e6904f617980f1827a07bc14782930df6059c030822d00420a2c00784ad00163e04078866504765d82147c29302ce003c030822d03de0a3c14dc2a31f0d0a3e0b3800f00c208b414d802105f21a6414742f982ce) (ReplayFast.packedGroup 6 0x3b720c3c6e906be4c7c34d8c57008e0094b0d8d9b05fa07cc09e81a92f6e44cc7e7818722b907269929084835306a47ee41c5a30a42549889040835300ac69391408317014c9cf418780a611ba0b1c4c32b690546020861d007200147768151000a058c2aa802b2c360f3c8a14163800a058a0b7d5432b21020e9f1905a8073020c01c41078cd219948c5403980720106002917c80734c1c0208107000a039c7ef861d015a450c1a486e9030e00e47b5832f02de06fc1b09191064a1d5415c82df2a91061e056914306924ef417e82b71ed6455c111832f03e22de2020c6fb016e1d5c1bd833f26da062ca3f82df05123e743a585672f6651343fc923f102e1b0c020954282df00c4b8181bf115a46448ec966103c607940f890952d764612083d461000a041c9de8f6b22b2187400286810a9647d40ec88293072327495586290b1217ccb27832f1f86409c8a08e2f20f5058e17e918482a300147b5413d8aaa15647ee40418082147c2cb948c826b0604b0a411b841e10ba01dc2d506210016b0d803b000a0d740228c5680c31adc3c7400585fa046c002800f00c23cfc7b98d2f1a6200ec374854b039220a40a981df0d621adc9c683bd0c5218ac07385d50269046e002800f00c23cfc7b9803b1e4a152c08d8f330c0e0ef4789805d29e222ec4a9813d0d361ae47ad80370a0a162412d413d8dd2054a08dc00f000a3c940308f3f1ee634bc7aa803b03d203bcaa881af052e475478988f102a2046a030c005001e04f47b9816300c104f6002800f1ee601846978d31047e00ea030c005001e34bc698803b0dd23c942a5868102de3c4c0308f330c0e070c09e826c82df51e401d413da8e206a2030c05d0bf203bc0fc94631176237c8f4819880770014007854b027a018430383bd1e2605bc2a58607077a00ec7894061827a001400780611eaa07cc7e240618dd2152c002813d030e01841cd800f06963674ad281f31fc607140f741f38dd261ea0f7ce911f5e3e947f48f9702ae133411341c5800a04f4030834b001e32840688fe4830f04f40028dd9001e3c4c041c56b0a961ba41c5834905720d4c9fd83830762020a0b7c34b039a152c05582d101d104f609e80af000a003c0b78187062601bc03081cd05a203a490984ba830f018401dc03b2a5505be2a586e90736003c0e2806f062602bc0b7822301d22ddc050919882df003c8cc81c502c61a04007806f0626152c00286e902de01840f9852118c207bc1968d9d10525c5c98f8d190c522e742d185390d861a440c38c4b0ea60e5cb1b8c54830f01742af8361221247ac6338187117907be007806100de0c4c05781ee83e71974b33871d278d07be9d7834b0a4231120e2c54b0dd20e6c002800f038a37647b941c5801e00140e2832d2bee3dd20e2c00f000a067405080af0446376405780e706922de20ced3a11ee9063e1a5960482df06b40eb8e7f1e66359c792411b848e3dea050c1f10401001608d800f1fca001405082fd031e00fc0c0816f0d024aac0ce41a98dd20d1491187430e4505be0e9821d048605ba0cec05d0abe063c00280a10d024ef401f811b027a152c00786e90352067408981d91052054c68c86290d621adca3885890b2a18141038e0501825e5a0d4c54b05060d149118a692c0a0d843a191eb122e0eac45d82e70c06181445782c100fa3814b59418f85fa046c050813d000a003c9de818f22c1067e06082da831f008402e800f033e0cb41978829056e320c45d818e833f01f434092ab00ba22b48ec800f2332518c84f419d865a5c5a0c7d06d28c6446a08dc00529660286002813d023602840cf828b001e4ef48678fd105fa457c02e81f129e222ec45f88df11e6067484397b1206606d40c78247065a36748b3419d9c0a1bec05b9551033a40ca0cfc0a1023604f4002854b001e1ba49de91071fa20cbc02e82b9277a433c8b3839b22be067c0c788bf206623ccbd89371210d0286a3c8005023604f4007854b077a181c2f986e907364ef4867910722be421c018832f036207a405089df115a40cc8ea950f01da321209ac22316fa07a40f88fa48237046c019813d001e187409a81a9028a3ebca1994be835306a409a80050236187434c82b70066003c010805d29ce30f480141a9801e439409a800f056e00cc17e8fe329ce427209ac11b026905462a583bd0c0a07143aa86b10d6e4d1208dc151027a5c0c45691d5065e00cc002854b001e43947fc8fe5077a181c84f811b2aa203b4642904a82a3003c17e9198800b003c8a3800f1dee02640d480eb02a20cbc14582f106262e2c25d80590a96003c2d0800525c6229c4578e071052116c060900303624032002c5a10a964af49fb869b0e3a4b8c45388af11f6381c00281ad07c6599c2f194b08353054400781a928d63bda0d4c6810a4e07ca0b1c6810a9635c40e98179046a16941ed82b30a424f3438993f682a3152c00786e90352058c11d839b02a2097c74f415183de3a4402e815084bf003c374854b07363bd475d8ec503923abca1681ef1d2108ee76293c91dbd08d634098731ae205e42d2881d1cc906a604c800f02c603ac0d484fd0a42187487295932096072484f81b103be2dca0b1c1a90d02327409a84fd0a42152c04c872b01ca2e9c0b182352a7a4c5c0604235801e22b445889552c320f9c7168fe4840f))))) (q (q (q (ReplayFast.packedGroup 6 0x76441084e7023a0c0eafc831e85e717d49c7425b81060ee211dd6791961020e11d8083074108662928fb681070864041854d0606075c9908147079e086600582191fee020cb8382190476020c17f800b028e096c33286c126de19fc66e425ba7423ec210cc21905aa08ea10cc2ff001608ec041867f2742153410c866503e2310c11182278c0e07346b94219a74202b2041c23b0106003c17f82191ee215540198370843308ec00580832c460bfc0a3821906660c4210cc67f06ea0862041c23b0106082600580df801e3f7a041c23b0106037c70f820905e63a14687805306423e3a104c3f301bf020c11d82ff05aa139c41084e50d0622345f58be7023a076401f818109d249dc3ed81e3098658d4173820906de003c2aa84f3066600cc04e957f212a22b41b096bd2fb1020e11d82ff0016051c183825b069a0e9c0ec806b03020d3c1d88b93181e2f8c61d92b104b232041be822701be249c63e808302163caa1bec433045a040cc39815f02c6227c1be8c9087630d3c0c0800f014e437c7b840df8d0207641a785550c4e162406f43a9983e307431a8c26814f61cc2d280a6869b04744108beb03b208b40c085a50b8a1b049b7814b180633646728c21069a32a21a7c1f92161096e12d834f074f0cc41998f50869f4b8412d97b10302070c0c4822d08ba18741d38b7504b20d3a1d3c6a70d823e2482d8c03021a4a3a1a7cc191796305c219849d09a65004229431f82960ec212dc11d1042070c0c4822d03025ec4360936f029633946018c2104b632a2181c26b076d0b3e1d39304847746841e58303059e09ac17f823b21d63bf4bb988bb115e4f741db8f7a84770c0c167826b028e0c7c11d854d197508ee17f8303059e002c135834f044608ec5c3434f828e0c0c167831f00160d3c1968cb108ba542441081cf25c203ec24a84b304510d3e17f8303059e43940f8834e874f4d54bd79312869f3dd416c8ef6859f0bfc0a3830307960ea41d382cf007e002cb3581cd0476088c9b5834e874f0efc87283a71ee90efe1998f748753002c1df83a8874f3fe48be4069882e105403483a686070c0c0a391a5085210b495a8f74885b0c4c360806f26de31ca214c09907e7387c165430387e64692104c3030d06070c30396c12ed61374104927687e7002c1f98fe4880b361c26843f38d064e847ba80332d1622b48ec81d909ce49dc7d5917c804300847ed408b81165a8a1f5c00f22b10f7e01682e530ce5b321e7c6c126de331a18fc26b00de0c4c360831e8797002c7f242f989e60be4a0243c9835e58ea1e1c4f305f2547a1dfc6c126de18748728347264a0cc40f8822318710ef60078f588773051c8b043b188ba124a1d5cab515663472183ce1f060d0ea6b118306863f4dbc5c74147863e051c1d0c00f23190e5ea13896e86fb252caed431fa77a051c18f800f06fa3bb405681db264a0e0600781c486fb143c18fd3bd063d0dbe0078f6a863f051c17f831f06de3e24075867f17720dd63328f4286df051c18f800f01d60bfc2aa836f015a3bcc0838373804e365a1b8cd970cca43d21b7c0ad061b1994186434386262e4218fc1470d7e0b5218ec1d125a10b2e34181d909ce0474a458bea828f46840a386bf234908f64258492823b1a0c410811c828f43949de831d028e48141a182ca828f4ef418e84fd05fe5d042d09707062601bc18f836f2b56051c5ed823d03c230320a3c5d118d618d431b8c791866130c0a3436f862601bc637831f98d217242f185e118d62f6c63a85790f2e5d3c4ed926d0b26055c18f83311d890d3ec0b823b044630ea18fcc6917b6311c08680a518190c767ba85a122fa4ef48d290e51dee19fc9ee8059116222a4a6a84c9209504b60a7812c8177007405d431786620ccc7a5431197260d04183d36f17790bfe8cc82fd801e4612167c32d2bed041633f810480b70ccc36f83690aca5b7c48c91f325124adc8eb970b0e6a0b3cb53805b095e512a179c33305e50be6461824685ef00cc19994552d150bce1a08b9285df0c4c1a38c468497215462d824b18e90b9601697b685bb00cc04442dbaa2a210c3fb826c84ef561400e827685b3350497a42cb862601bc5c8420586aa08120e0c1c105950b56007919085a30eb4a8842c983a205d4c0d42bf8b7a0afa161cbb9178221545e242778f0e09da15fc569258502ee00880ba8573152c325413d8aa604f2159c3a9057d05fe358817e8537169449742938f8661b2147c79506f909de3be93f084c71f0418b425f800a524a12dc42d1b8d091e04a83de84870f0c115423f805a5b3210cc0e71771001637d80b710520012012c0ad21b5001601283450a961ba439380050a961ba410c826c800b009435b86b1000a08fa10cc0250a960864ae4423f9c524e3205dc585017506ee0dd823f196e32ca11fccc51986213c66040bb8176170211dc0a126ca3eba0f4c1e91fa643440f2908883d302847d681e91f4508d60168037006639ea113cf390182401a103cbc1178a213c5e14201a2ce01f47bd41f3983230341cc8c1480ef130c03b41ef8b56049a0d4d1690cc645d20c3cb972e9a19441714151898612fc3a74041907619f44474025804a010201cc039081612c446c84988073125c24a843d11b1009630e815105fa00e400286e906be315c98f8025008e1a6c0c397ed2f6e) (q (ReplayFast.packedGroup 6 0x964a03400d82d602bc0c08041001a05d405981991e663d6c7b98f6701de1a040ec81f9281a09e495884b52e9a06dc0b187fd307216242d1859503aa00dc6988d2f26ba02e45f1810b18fa119c8de83fa81730174279809519ce0d047a5956312a247644498513017107560c082791ee621344e78c0f07520aec1b08ce7268e176c9f692fc836f0c5c01f82830485066606081d916e902ce8248f25206640f480181b706661a040ec84f30166013a0b1c163090611fc5f18c0f021631f20b1cc05191e3094085847b195500360b58181008201ac3408175001a1ff40ec98390b12058c0468f331eb63dcc7b384f3006e07e402e95752ac21bf464f408d8ffe0ccc07d80c1116a2f2c60f8c0f1236217c60c839f074609642348367086e301c60b808d08a9058e8248f25206640f4801833309e64a3c059c05d0dfa55d2006c681012a07640db80b31e663d6c7b98f6701de07e42fc84f3006e0174ab0957511761b7494f88df12a600340cc827b08a20ca48de832d07de3d2a059c84d0666030460f8c25181e120c0598c1902c6216461341b7815e3c94819903d01060ccc0c3c405040105d60b581750ffa061c7ad81b72065061e7ba81c30d02189c2c483332c9d05d60b58175030e3d6c0dbd15501f622b48ec8fab25c1061e0ba80371eea070c3408333009e4b4c36e969326dd05d60578f2501060ccc21f820082d7010442680db807a06040b540839e4a40cc80d86a705ed010602082d5030d010602080db01050476007918e808307548fa8217277a0102046c93911aa1fc202dc00f208101060c383a1030e0b540c3800f1ed6061c00781d502ea52dc04690311bf237dc6fd8fcf01f622d4456891b138a476402d915b0ace20ec40d8211129e06dc37a8040811b075433d818109ce5c6c3008be717d6047404681d9069a5cb42ed87db2e2600fc10a963480830b8c020417582ea085e045818682eb061c0ea800f020a46540078175020618bc116806b0cf63dc419980a7191a268c5f14187a742061c8fa81d4830f451c7ba818703aa19eca5b8217235246ac8c18fe906664ef426b9166842f468c8d084e71fca45f41b486df00ba4adcb6c88bb10564a7c670888c841f0cb4199832f14d2413488f976b05910806827903d1f2e135c819418783aa1bd40c38217129e0e6c12786211a3d061e0ea94b722a646a48c18f7b1fd20ccc9de855f05520802020c20f0cf610442b3818709ba1f6c02042178dea19ec20885671076350c273874905c649dc02086d7041e1f6c3c68bec83df0fe40f741f380621d420f4c559248507566a3800083130cbc26b41478a9a089a08fc08b228d020e0ea81348003020c000808a811b14bc25c408b801e450a041c001228d013e975807c8003051c04191710106051c17f80010116013c046811f21b23b9cb84932500864244988903a823f047cbb0896f0cca15541a3882105ae19fc2f98b411686337c64687011259047e75c970721720bc419882ee819b19fc175408d828e020c045804f219e4c948439707220e0cc40f09709068e010c81981af181d013e0458083028e45d4341882109ce22342a6842b03ae0d1c027884b2c8d022e0008083028e0bfc12d808b01d602347b2830d1e79023617f81470106000412d808b001e15540568edd0cca0dca045c25b05fe15540008083028e022c831808d1dce0e3c7b2408d877a208434184e7111a221c08e8beb0f562f9c0ec808d10962fec2498341023e052c221827304f2167495c80bf21d9023600784ff07160c4c0f980c1063d022e12d80010106051c17f80e5011602347738f6521223f64bbf93dc811b0764341882109ce09d4bf3888d098608aa045c0e50aaa0b2c7738f651fb24f7445691d92a9a4b8203cc91b138a476402d4001811a5c1c046825b05fe15540418147001e033403c81890aea25bc46f80011bfa022c10b8f2f1e7a55440f48f20842f003c6fe85550aea25bc45780790666027c48f81e987ea017c01f82830682261401196b730c9022e0078dfd00f210e2000c0e703d206a40008f111e7a022c11d8f6280030ccc00041a9839e181c16741898cca02b2066c08d04b6020c0a380cd001e3d6419981d90682303c060813b8d3240c2066c25b05fe020c0a380cc81f70cccac140cd801e15547ac800f019900062aa857512da47644b788af1b2e560c000900b29e23e52066d7b1043640c2046c0fb306603ec12d8083028e0bfc2aa808d019a02b4332976112de22bc7af8fa12c4a41a2066c08d06221554303818915662ad405686652ec225bc4b9896d253e246c066813b1a5234947a38f6307565064c34824505e504ee6cb95f9027503360e78311181e2e4c02f856b019a02fc0804189811a073c30383110aaa57e49ed845d042e02b43328d972ae63d8c2d69418819b033461d83612b01023606a8a1f144252cc8318189221a3d9484891792e0617e4046418983b21a0c41084e7023a487c446814b047903ee983825b0106051c17f8311035201e40738b9303d2062430381cf27b64b8422e8cb1173e03fc07d8229083a126c25f845326764bec49f94970f2227ccbad8bc283d3088c0f48b86847708ec97041a98622003c2aa830703521a0c7ac831f1f9e5304842431f90420a6c818431186620ccc7a343078aaa0c1c0d4cf65221a06a47d043078c0e) (ReplayFast.packedGroup 6 0x16c031836e837300147c341b78dbe155ca618973138a4da44b691d910c6014c11f824d2f2a572c9ef8133086e0db41b591e08367156435391fb055e25444aa91d912e21cca09ac6a7026905a6007802d2bca3d243538168833f014c45388bb2c92485c5fb419d801e3dbc4318f4883331bbc91186d504bd016e02d808a831707346c7405b80b6057a0c3c0d90371028e05195fc82bb06c415341018a9a0e6c1bf86730de249d4ad5405b80b64fd402d80d50202003c7e74101801e014c9d980ad273e455c0e4931d1c2240c206ac0471b19016e007915900b603541b7800f000a05dc056810107b2461c6bd8199212d040602d836f01aa05dc056854507b204040c58381015904062b5800f033204047108d7b1b21040600793430b42003c0808665230904062a2800f004e242c2b892a912de0cd445793e703be06c41e3912f20d50356007915906de003c02d8101015a3f7c0078005231a057406a800f25ea22b434a918482bb156400786010ce64c8c0d693e72e6622bc0f1896f129e4a948c840d5866a0352080c0df001e00140ce832d02025d9c84b837b0dea0c946d1801d0026461c10e8186820316842a282ad066a0dec37a95e5020237240e9815c833b156497a88ad23b24f7cbb38545001e0ab45fc4101866a0cb41bd95e52032444408091d320d506662a2818b8c0e0e1a0c4cf151efa062c7a1405b80b60faa09ec81d0eb6081208ec66922b902269ea979f2655016e09e836f001e04740c4918f015a003c013890b0332016c0da80891c524e1c8c841999216003c714862c831302b4007918f001e03cc8c6411d851a04742d0868103125d9c06c81590742003c12494c320320e5c835418986f24f640ec94ec827b062409e800f0a8a1684a978829231904f6007836f231e151436f81990b4254bc62487fd29861a6c09e41998dbe009c2a285a12a5e1ff4b0f92d283130dbc0078fdf013a0bf402981890d02138cb6d4189a73e02b20c3d1d32085050e9708cb106ee050a0c1c84b2eba207c24a4143828608a20c0c0a117e105d67c486631ef905ce0c1932882d7013462686bb0b8614320b1c5470dde0d2475f94a12aca52420a8c1510485057e0078eec827b26e438240d381a6515a09ad5e51e910356af2861c803f10d42a0801e81670cfc15040918e4e207c053404f920a0d2437781fd08ba0ca400e828705120e44bd1841d081612fc65e95850a66209418c8726802b0a0cb4d803f08ca00541f0976b290100869de800d801a022c8a3800d804200340538091009e1d82048c0050121013e141803f022636144c28741009d02762aa81e88123152c40e868302260d6c8fa96b108562fec42586050c065f1c44587c52d65013e1c281d90d062084273888b0f8a0f0493b402180420354048402180420fac010804f27420dba027c0b30dde0084027800d054a152c01980a7109a1a0c40e97ab013a0cb412f91f50d3604f4bdb409d801e08b409a9873013904d601997831f6d0276019809d115a476445a891b001e3f7c713918f212a410483f91d706d25e24a6081f503ee5c2c17497768167013c0594021809e00840ce404f809e0fac8b0804f809e024600681d9026a029a046c333251d013e046800507421a040ec808d001e4e840028f6b001e00cc723968b009e22bc353896f2cba3eda046d3a1000a02340b18090811b0c5c0468f7681231bd40af86810302076400293a1001a05ac7bb8fe7214241348bf8091006601f42af805d0366530445694e502e6466a0b5c68103024e840b5800c82e7078c0b987392e5905ae0ec80a726de2fac273804f0b1209cc7898f671e963ef4ab141638d02076400692e104b2029c30386f508ba30fc4108303258d057e340829b190a35c408dc01d1ca9024627986f5000a3ddc7f390a1209a45fc049803300fa03bc268805d1162024444b410b8dc21b8c3ce858b2a0503ee19980790139036e34d82e7290102e68ed91d681671d8400640a78ece00143b24079916a01e4456408d862e0cbc88f400d9a8e0032010c02122c245f430e8189234500369de93a1001a022c00683a1011a0fac006408d811a0dbc006408d801a33dc199800f0066020ebc18fde801b451c9d0800c80830d040ec86072ade11740e0969305621bdc12e829e801b003402084a51fcd0106006808d0082213419981d9014e3f94340818100160354a5b80832066421c8af820d2819029e0ec8681030261cc6b890cb08fe036c8418fd11f721a9c027408d8e523c4a041c0d52b3d003600680831eee458c8bf855f011a413499e80c12a7a22b48ec92b7234e1bd414a408d81063ddc72580b7001a02bc0c08103023616640e881ef26ba0234197820f223e11648de408d81063ddc8b1917f001a166405b8e4b030207440f7935d0abe01f426b88ad052a469a041cf75014e0104006867b030201ac19981d901061ff4b948535267a02cc060808d16e902ce0579033207a080403e855f0551020e199808301f600bc0b188ad25a609cc8ec852b03c6082cab0938881070ccc0579033207a061c04140a7801a19ec3178181045a01ac08190cb014e0c5c5f18c8d0cda057a006c18102d600347bb9163233645fc82680b3033e4282059d17f1c9602dc30381c32d825ea49708cb103c6004400e9561117622bc03e9703065a447c158970d2ed6))) (q (ReplayFast.packedGroup 6 0x1c0079159010a001c02d8057004e0ccc04b800f01050276305816a80af015c1b7409780ae001c02d800f010a3dac199802727ba22bc4b785a1012e46146d0976123222fac05640978b4215142b486010ce654bc99195e90ffa06b436e92ca80af099c02b4085801e3bb41d08085000e016c1c98057008e003c377834b275e11e4ad298171c5607140564085800a003c8c7800700b6015c9e485570a96001400780b7072602141a986b50d5e351c15b8765012e34b47b48f310c5a4e34791842b262202b204bc00f0ae65a444b7832f115e3724835862d25ba4062042c00700b64f241c98313270600141da80e500aa2e341a987650a0e59ea02bc00707d501561c993830685001e0af8007013a02141c980550ab2025c13580572412031c11f857305e225b48ec93df03c604340c094af0ab20f7c85e410d839a181c4e1955a818f15340078601049a0f4c05681572089015e02b83930016062402b802d298a140c0298559001e572cbca823f049a15cc1b3839912e625b44b491d927be078c0998f870ace253c339828f262a02b47b8882b046e219204bc08500aa5314b4b85890ab202741c9800b001e025c2b9896d23b24f7c06386812b562fe2063c08500aa027404b83931c3e09342ac857312da47649ef813303c608fc0298bf706ce25c4454814f05ea0bb4178979500ae5314b4b802d0a060254279810d0d3a1a040ac82710386031c0f6827f1a7223e2086c0571f09025e0428055298a5a5c2c48559013a0e4c33d93271c3e09342b9814f12da47649ef81e303b209c202bc559005a04d4bf44055810a0e4c04e8208808322bc9ee400780825c1c02a800f000e218c7614055813a3c14003c041010a0e4c04e800704d6153465d8085072602740058055001e343c10c40558726002c6878ff2800f00b42ab94fd0b12530c4b888a912de0e4c005896d05ca343c003852503ae153494985f30c0e13ccc2f809726423e7a003c7a10b1223ec46f83930016075c9938fed000e4acc7d440078a9a356c6ac8589005a13cc04b88410bf2091437284a105e24b3c039800700ae01540918f9b0b1604340ad877303265aa40cb4123ab4a0cb409640b9a9ae079405c4041801e3bb40208557013a021468794c3072625bc00588af12a63c541c9800b005a5fac9f38081021e5c0c19681ad25763efc0908f9a8083027409180411d0208b42ab803302ea05a419986df2d16365c96988b5115a27148ec928913de475a0bac09d0726002c74940418726002c68794c312de22bc0ba8f151a16343c01683930016155c04097031aba01047df4175a98625bc457855705ca1a6c687839300163c54687802d0726002c2ab93e701025c0c0608fbf303e3e6a0b4c09d1e0905960da82dc813b003c7768085072600142a5816902ca2e640f08445105203a44aa92af12e202742b9416982d2021400283b502ca528cbc09707088a256c4aa88ab12e215cc2aa93d721de5a04894416582ca06e40b4c55707aa0b92096c2f1259e04b40394165801e00148c7802d29863adc775896e826b1564b2e823f12da0e5486041238246021402d81350d02076427184fd000a0d5464e854b105247d414e92ab1a3208d4bfb8629030616241f197c70d36148492585030376255c7548e851d6a233c0609720826b003c73e830b1ddd048e0428ed681931d840004085811602149fa80c8820f1d6c40e925b0cfe1c94bfa88870c461a4c0b240cfa6de1c32064c08500b600b40678005076a032400789a90392041c2b8896f115e254c28085030b121a6c1b7953d035a519a064c0ad09fa03641bc943d067e1bbc19280190512032429c86811052152c39386230b461b0a067c08500b6033c091800f026a461c7b68d7b121a425a09ac00f032203cc7b48f6f026a107a091c3a1015a0644091819b03221a040b48d3b035505a636f8191005a13cc7b58f35012e17e40c28d1d12a25b5c0ba412383223df2067c08500b6033c0078123231a003c0c880f32bca3dba091c0cf00b6003c8c6800f0322067417d81690cd23dc2067c08500b6242cad780cf2b5e43c2067c1911e85021602d81c1010a048c067818b1fd6115cbb0418ba98e3ec2067c1c1067a016c0e080850246062cad280cf1f32055c02282831fd6107cbb0869b12e20b0445497d6819f062c067841f09fa3162067c54d1fda3eec4318fef03c2033a0c5c33d01be3ec2091c0850382016c029812306ae56940c5939f03aa414a0c5c55907be0d5cad294c7201e4c94a6380530ab2025401684f320ca09342b994fd12da099408684032179048e04281c100b6048c19e8053273e56940c58045302e067ca9d90a6833f014c9cf90528317014c9cf802d0316055c644953b2cc6229c33089530a021624ad590a9036641ba0c5c053273e41540d9901c8247070419e81c1015a037e2a681d723f9021606f805b0382062c9d986010ce602b41ab95a50a9a00b409181b7039a605c04280ab00261624b4c9697075e0ecc4a9819e836f06dc0eac157049906de0079001208e19a463f418b83820cf402d81c1036e18042a695a507a6003c9d9854d015a464c82281b32a76445c0c59098836f06dc19e93b3005a07542ac88a7117625bca6c93df1a9208dc05641d5ab4a003c9d9802d12a614042c48673015a410cad5953b212d07262a5813c8383) (q (ReplayFast.packedGroup 6 0x539c0cf41bd836e0a741508255041e01e408741a38dde0d2422e81fd058e06f2070c29b00660382018c1350c3a4adc018945080df4adc03791d681ef0cec22e95f9038e15045b58329002603da0a1c143121103de19d80f72bf2268418081c708ba1504307837703465d7c194842304dd0c2612d94e703390c1e15b819886074c940c442f385e60a6a0b5c7cb02d501560358054809f5ad40274101994a04020c3c8f5030d0a1e14394bc857f182415f407f8a8e01fa102d26f10861fdc31141c3849e07040e1820501f50ba6060809a81c303c407082e901f6097a17ed41f12bd0bee031821085ef028411b42cd80a6573c17f81b3059a22b2179c25f061608aa177c21106160992176d2092a7e5692037c1e503090056b4d84630029000e001806e85d7000cbee42e9800633ea173c003234d0b9600191a285c7000c71f42dd8006390216bc0031a010b560018d9485a3000c72542cf80063de2165c0031c6d0b260018e388583000c70d42bd8006386215dc00321d10ac60018e50855f000c6b542ad80063932154c0031c2d0a9e0018dca8543000c6d4429f8006373a14ec0031b590a6e0018e7e852b000c79f428f80063cca13fc0031ef509e6001904a84eb000c7274273800638ea138c0031b5d09ae001867084cb000c8d0425f80063be212ec003223d096e001917e84b3000c8d442558006439a127c0032099093600191488493000c89a42438006452a11fc0031bdd08f60018dea8473000c7b942378006438a11ac0031de908ae0018ede8453000c6ff42278006380a10dc00322c508660019154842f000c8af42158006459a108c00322c1083e00190ce841b000c819420b80063802104c0031c0908160018d6c8403000c82441f78006413a0fac0031d3d07a60018f2483ab000c82841c9800635ba0e2c0032019070e0018d688383000c81441bf800645920ddc003233906e60018efa836f000c86241b38006427a0d5c00321d5069e0019086833f000c801419d800642820cdc00321450666001906c832f000c6c94193800642720c5c003214906260018eae830b000c8494183800641f20c0c0031ded05fe00190e482eb000c8d24169800638f20b2c0031c85057e001918082bb000c8bd415b800640f209ec0031dd104ee001910e826b000c8be412d80063d9a091c003227d04760018e1c8217000c8c1410780063aea078c0031da503860018cfe819f000c88340cd8006446a063c00321f502de0019122815b000c762409d800642ea04bc0032035023600191208117000c6e6408980063742042c0031eb5020e0018f74801f000c698400d80063f92003c00300424312001c0970246031c0198083001e001c1c980210aae02b400191850cca50bcaf99095036a5ec482040038246020c0078e29000e0e4c01080ad0006152c00680c70df602dc2b48601120607fc136809d0dd649d4b3d400d801e00347ef4083800e020c06b808a810700347e4800d000e048c04c80852ab10036007800d01190206ade80a6801b0034001854b000e020401f80af0df602dc002969b24460d14141819905a20eb415e817f0722351c2388421019a029a006c081000e1a64044808300061bec05b854b01020d44083800d001e0276820816523210226006800f00061bec05b854b01020d44083811d0106001c2ac80850aea25bc0ae88af25760224bd890848113003c04290308107001c001954701e20202006c0ad010602240018085000e0034070808106a20c24007803f0df602dca208dfd2cba01449dc896d2d2a0f12044c03300060214003800d01c202041a88309007e1564a2086d12f6d020e0578083000e008404480e7000602041ae95f68113001c04180210102000c9068f428107001c0019547010603847a140838102000c9068007007e0c241a880ad04aa5102040c09701060204091809d0112022a04ec123013a020c040800f0006042c05c80ce8217003c87c409d8246020c040800f010a042c8998089834e5c0c19788b5115a246c8ec80888107020c04e80330102003c2ac812d2be606c40078003056e4252096c0030a9604f48d940cf856e41aa041c08300050276040809d0216000c2a58031001e156409e811d2be606c4067411d810a0472085c00f010a4412067c003010a0adc842409d800e000caa3809c810302040564097801e02360018005231d0206003808511d60032001c0030741006e0f294e48007003c063800719ee3f7c09185590006006c01980808037006c0918003000e0214007813b0ab2086a00dc01b0246031c01980030666001c1c98021015a06fc0078105232102261b491d704720e7a00dc123018e00cc0018333000e0e4c01080ad037e4a9c45a89bd001e4dbc7138e23019e4104046810b012d000e0458007025a0f340038309007e048c0078559010a0ce437f932b01121edc37b801b269a0d842288135015a000cb499094826b001c37f8339007e0c2499587b7010a022437b801b06ee0a0ca5e877f01c22614a77412d8246003c042812d21f22744899412d8246003c042851a821b1534303810c82470dbc9838006821b073431440c7810a0faa04ec0850779015e5c48056812f1c1c2ac89bf137a22dc4b9960d013e08cc2ba4085a77a001a041c00f000e551c7b5405b905a032202bc65b0cb2182404e400782be) (ReplayFast.packedGroup 6 0x14602780f1002a07d404c84fd193a0bca027c04f013202bc1c980e5002a05640fa404f872600540fa8235025a0264083951f117622bc02780e104be08acb1281390311013e09682352a3e22ec457872b015e341400a81f505ae15b40278189285a18b4115404f8dde341400a81f505ae013c11585a900fe5642027c3930e5602bca9e8031835a068a00fc2870849005600f80b300c604b400a804f065e01440da803080a3083c26b8024809f00540968063072602cc051801f005e040c05780cf013a0a7c15380b901f60664027825c802b007c03180b3002a22ec4578051021e083a028cf4d002b0a0c031812d028200bc8f992b700a201bc15e82a9027a0474160803f01f6008c00a813e80df04b403192b7003e01bc0124063816608440578063023d05060a0811f00a605b445691d9014605420b6c141003e4bd495d831082830d340598210827f028c173836923ba4632059c01f02fe4ef40c0805328d9007e05182e503ae04ac0b482dd03520e942b2812b03ae06a445691d927be078c0b68369023e0d8400f80b304ca04ac0eb8137059902ce0b68369023e0594485856503ae0d84051812b00a600bc04a80af0dde0cfc059947f027e114400e827b00260a24456943123b247549ef81e3028203040d980ef27de14a44494141828237c4a1d878f1d7e53ac2b641d7842205b40eb812d06d20d840958053005e0254279813f023e22b419f947f0dde09ec44980ef2d4206ca0ebc12b00a600bc051826505de0b94306811e82db04ac029802f02da04b40eb81eb0c1a0bbc08f41eb82da09920ebc12b025a15949d488bb115e06a6017848b0135064e01681be82db0014172812b0aca4ea445d88af027f00bc340813e82a347cc17241418eee1e142328276827f4aac174412d81460b92095c18111d6008203dc07b256d04a601081b882430b9c151825a80eb08dc0dd807502b902ee1aa84e301b2035ca1e85510706404400e80132c3a0c5c18a4009801249a2051c00504ca00b4a21802d0b4204843408129015e028c02581792432131c6b8821d0a72150400e80bb0bda0d94925887902a1028e094812b005a4ef409f812d0b42151404c8121015e38c40ec8827102a20849e78603189a028c07280a700060d0a051c0a3027f0b5c16a827323a60722096c099055e095c16594c1032d04ae04181210a1e00b2094c02d2ece0482047c18303fa03c201dc129011e0fc401d41218242159c09f802c824305fc17f8121025a0264002802d015e07c409580e30272088c0a081ad03620c040ce97731176043445795c3033105060ef8b70827316a402580af027104b60bf8121025604b417b8141040208d40c9802f036a014c13741418ac605040cf81f5036258b20a0c1b5257658b445691d505d504b6057823a82574ef40164121805a02bc9de812105da020a090c02d0a8a4ef40578121008e072c11182f7025603a465180b4825703540164125827a041c0c48235065207d2090d3bd03d20a5414d82390052101a08bd4631176432c45795c3019d04066b8987308e6546a016c211026a0014080872b005a0bbc08f826500ba157c01984f3012a0cccb45964f1132134445687a10d3a0d8c4ae8125083237b4b1485792506098c4d792d312561f8c4cb402d8202001401681170ace04841a68100822f0014080802d069a045a090c03302561804339969f115a2544a9e807d254e06b419681210259045e04c80af01ce04ac086811682734d440b696be825f00cc0bf94e7036504b64e880c6825700cc12a8d990611045e4e880c7013a04ec25b80cc821b1694024828b020602bc1fa81a903be088c17b812b16fe2dec05d87a5170204bc1f6410181065bc401640b58626000c5bb402d800a08441328279022e00b40868567020219ec18580b502690406317872b02fe050409a402d821a045c080802d03d604b2016c67b0ace00b40eb80828203159c029813923b24754300867304c24bb4012812d29ea04040c24139914a32240bf40b58272274411f823d016a180445789532d3e54f4b0c88a511c107ae08e82bd0641075e30093272d3e554a0a0c55f005a055c64495a1114e22940f5895323b22574281850123ba37b4b47869d0281043613c810d022e075c09a8139805a5a2c45888a9115a25748ec833300a602542af84d12ac237b41b38363027200b4279812512ba0ccca359469250e593c20c81ed05ea4b7a0ebc1d702fe0c2c08f41d780a60d1a086c117048209e409a808305fe55a4016840702fe075c14b82df0d02043214bc55f005a03bc67681f9052e22eca5495a085bf153416f410d8abe00b42798053012a56ac08685890ffa14044ac895112b626f48ec895d024a22ac8f5968f1bda59241b183950b6e1c24131870c8483047c1208082822f045c0c043218cf615340eb84a70641045e108827906720d3c010817f026a4aec45691d900660174a739561187a06cc0f182ff0c0e159c339894f0dea029c08b434f86720d360578062868f30f417f411780ba157c8ec895d2ac247740f18361022d0ce69838082865303bc0d7829685ef52bc17b43218a9a0e6a18fd36f04210c6601080f0862f0744b074311828a06da186c60704d90c0667a8eb085bf4c840cc42c7ae0e033a150c37b0dea59fc16f8f9c84df27a429194e483fb009ca7341c782b6)))) (q (q (ReplayFast.packedGroup 6 0x47649d9833d041e4f7ca9c81e3034e073490d4035806a0124353801b065a0a4406f820f264a50740d34037803a00a4300867300364c740968049012e02b40678037002e00f44dd9869065a037c04e91452a761624ad58198807b006c98e8097006e22a44aa8c890a025b8404e403b803a1804339801b263a04b4024803b012e033c01b801730f100ee00e80290ce6006c98e854d025a01240f0981127665ca42c487fd007a00ec13c822b119210c201dc0490dbe00ea01ec6df041e00eeb439562805334cc00d401d81aa006a00bc54d0ffa5c3a00ac03b04d9001e01e801d000e005402486df002e20b41c9862f00d1005600a8083023e4e8c0144007808a00a400d8043000e16a4a0881dd009d001e014801b008601142b1862f0092028c04a80af03ba482402980a9009e037400382430306092436f85f909e624b44c991ff020a454a027c54d2a6e03c2022c029002a0114b788426808b00f41c980290092028c00a82cf05360214bd88021051e017414a403dade200a2018c0490d4e13cc04a95b90b121c1c90595628053006c9838049005213cc00d803104f2158c051803d0372041c36f852d060500f601e803102fd00f613c803d005300c400d8049015e00a4027806b01d2047c084819300f25aac0d380cf008a556a027c0290062006c13c862f00b6064c107824906d2013c0318215028e069a014c031003618bc014805b1a6608aa02dc0af277a072c092402984f200a400d8031080e03541074031803600c49d9811e80a74e849d980f080630e4c02486fb0c5e028c037805300b600c203cc0492d56006c2fc82f9058d00c602483932512271c461803080a7028c1c9806f003604a40cd805319da22f44549707259e0232037d325003501a605186fb0191018e07783c880bb17e41e140518a821bac37687112715013ea8f8369009d012600d804904ca153c051828b015e01440f0834b0dde532c05595cd002603a419290bf07221034377834b2996004c1928e73031e20a41a988d92d622f82028c1e106ae153c95f80ab002651fc1d9960480931874b83801500923e12027c8bf132a23044e28565105a199c0f88d81278901363c587790d6205ea024c01519160d4a01ec037080d00ee22386550067182c3fa826c80630da4a0291d72976062401080a0804b027401281b723de083a00ec01501463e1a00dc0150105005e02983692db1005600a812d0aca005c00e804f0b3200cc16b8d050c02152c33985a51cd254bc09e8ec9020e204402e81890062006c11540338066009c0278015025a005c00e854b0ce616949d28c7b1d9206b404d88ad23b25014091808f036d00ce0578015009e005c00e86730a964e942d28ec904420e4c48585992a5e204417d80318b5205ba00ac01504c9006e0d8801a802b005400b801d009e0844339860103be4c8a00ac0150322047a00ac12d0aca005c00a836904ca0ccc73381f504ca04b42b283690666399cb6f869b0726005c04c93e501c208aa016c09f23a2480a00fc04901b5005e09680171ba6007c02780172c625ec49de85650432069c10780cf00ba06c40f28148803f013c7788016803700cc00d4017803e005c01d84fd005a00540fb81c1012e0cbc26b815a803f008401d97b1025e13f4016815f0246009405c9094802f008401e803b006613f40168015015e005c0fb81c50382056c03d8031038d005e0be8021007a026405780e7068a00fc01e803b09fa00b405786ef003e0a0c00b94d3010d00f6010804d007a00ec27e81bd00a2047c03e88ad23b2135c09f82a9058201e2028c03300a20cbc19980b9033a2dbc12e405182460934a73833503062dbc063404d807613f4016806b025200ec026805109fa00b419982e680a300ec27e802d22a1013601d84fd005a43cc01d804d007a00cc27e802d231e1874a738b6f215d013601d84fd005a013435391b4809b226401d403d807613f40168033002a070c0fb403b802a00ec9de820c807702bc04c802101ce08440be803d056a438428f85a9002e00ea00fd22305060eb401182e10721007600f8015013202bc17f807f19da22ec457801d01ca018c02681592e060702026c07f05fe0264057801d01ca07e40268051044602d2031c099015e0074072807f009a014400a809702b2088c04e81df19e9007617f801f00fe013409680630112005404b8393121633b445f899500a6041405b91ff013a32740bc825d003a0c2c08b406385fe007c03f8ced117622bc0fc812d2b9e0e4c48585652c5a4bd40d681b1065a018c2d0854500d220a4146862b04e2338a034c39312160054168824f003a0952031d5cf002a02bc0b38279193a05fa026c01504f202bc031804d00d202640a680e30219018e17f8051003e04b439580af00c6169403f8ced1176237c037845107ea0d0431d81df091e0acc996407f80a206ca037c04903f217e45e4819501da06b41e840638aca005404a819f03920abc1068ced03f217e4279942d05b2230c123962d12d60714196824f035a1b743409471263d01466cc8051003e009c0968015015e0adc0a181c280a300540808278809f005413c401f803e041c04c80af01c6013c078801503ea03dc11181df0601007e02780f11a0a00540fa82d700a208ac00ec5a902f20c7419d81d103de007407c80f5024e4d74bc683f1003d) (q (ReplayFast.packedGroup 6 0xcd401395c311fa00244584021a7ea0032003cbb910a22f12001c00d026e000c109856926360214c4280208007001c001804d0c0219dc9e185b5310a090c09180290491000e00195af0631001ea5b8007030100861da800a800f001c19783930cee0ed4005821900b20082003c393009a180433b93c30b6a001c067813b011a00a6005854b05fa5f7a003c6770c02009c1c98115105601341da800b043206fc10d855d0dbe0ccc9ee92d3116a1ff44e297712755000e001804d296e084c1ee8409082610543c4811312162db44228393032e3414158867b287e150402d830f01160bc46198c6f18a631e40c6885910a2303462d848518ed000e1718053005217142df85c7310a0104109867d25de213402694b7045a18bc001831300560d84b2a80670db21374003826b185e31c46368bd709561ef421d82d3026605a4b7a4007933a26644ee88ed0076001c20081330faa2f7201dcbcd185630d421987d4800f12ac003402ba96e00a402982130cfa171c020988500064bbc2b4968901a200ea014d885008219f442694b7042608b431780470052000c189852118ca30b46308c5f04d626744cc89dd11da32541fe8401000d00a6c42805300820134a5b80030052151c2a481810b6a00ac09a402980826214a5b8003008e014c2da82130cfa4bbc0268569009e00e40c0802900ae020a014c243011a00a40af4057826a11dc8f2404f800616d402785d12d12034409a81810057016430e802b010601c445388a5115e2574ae1965105cd013e2f896770a12053c34d81810106187422f811e808f62140298041042619f442694b7045a18bc2e785d300060c4c6168bd518c2317c099826b133a266446a88ed19fa001c62883fd24a2052a01dc61d0076020a020c047076a0104485820b0726002a020c3b50082014c2e38047042619f497794b70ad25a2406880d91c3e0842023c04100a601342d38583042619f4977856905c6015c41c883d02d61aec3c78535050a4bfc36c840d1851010602985b5042619f4977804d296e15a40239453057e62140c082e300ae20e4626854904ca04d417297df12be020c020811e808f6214027805d042619f49778cf300ca488c9be80bd008d0176ace80d9042259ec005405b87ba46f2029c67d0426562a027c00b04210136109867b25de4de44fe87830032019c9b9838908d211d40b8908280434bd445a88b1123622a417896fb00da13140a7802080930e2c96280cb003201943b781a104490116422821f0089011e207840d02e500fe2b4800c807300342a7803901a6011c1af978129462444a9580492cd200fc37686eb02ca0d64a1d4049830205fc35c800303660d64024856900a5012635c8003009e0134024805384f2055c03988a711be554417f404f800a1e0413c815700e6229c46f955102c60bfa026c1652a8501262b481fe80730d7c62b8013001a5e042a7827d27ea0784b838b9929460d4c6a388290e1e00e419280bf0626000c2908c0b185a05fc1188233045e315463083e917a9011626080ca807f0244391401783020034c198017030200349de8044802f060400b822d0b4a00d40418181001a4ef401f404584220adc67b40439306181c22e92e126ba30fc061830c807f005c2c4821119ee00f61ea901e805f407c108402387aa4a3a010c1d92105001e0038202802f4ef400b800d000a33dc1084017808a06b401e93bd001a0ce40ef81cf002e33dca9e88ad23aa00840178023065e073c0068905076a00fcaa882d50092066201fc905001a09cc02480cc805f077c13c4023808a073c0d9800d01ae4ef401e80450672005c0d68cf706a61a6c7a0858d0b160ed46a381df039e0084a9e88ad23aa0a9427980932aa206ec1648023005e24ac2f98080805f0ed44d440238a561b9c37289e9181224c40f382aa8043003406b80212a7a22b48ea8cf7054a13cc049829d057605140e29065076a0d4c07782370d3617e418d950d048a3d0460486e503f6162c2c693ea802f077c0d6800d04160824106802f002e22b4b4581f304360124067401783be083401781cf034e06fc104800d01ae0084107820b035a017c8ea9551042e0ed4021821b116a22c436f833313ce246c466869b002e033c01f83410506261414082c500465bf41fb847101fa4d748de4017801a035c0df86df0666279c010820f002e1e6c8ea9551042e03bc01782270452024c34f804d05320e741d18361099a1a5c0f185ff28dd01360df82270452046410c930f0fc60f92024c34907061bbc02f803f0506261437c80232dfa01340a980fd00c101169de8211001a33dc06b8d4702c2029a021d68b076a086a01ec00d01ae047a01dd201023d00de27f800c806b00d414a80c1038900d601a828f035e07a201ac0c10362067a018c82d0ac2199c182400d800e0032016c19b05460612014c059259e229c457947d01050076127815b000a0a8c0fb401b81e60b9200bc3330059001e00d801d025a001c3008673002e01240f097072646033cb559307045500760038049002e04b436f85650ce61534b83861d066207840184007800e00749838234803b001c05181bb2e0e005c00380492d56033200bc017000e0bfa00bc11f00365c1c0248135003a00ec01b801b263a1a9c13c8029045600d43398601002e04b401e89b730d100f600d812d0aca) (ReplayFast.packedGroup 5 0xac2d085890072020c013832d10524c7c314869b035a00ba013c0390106009c01585a10b12018c15c81ad1c0e22c44aa8501042100ae6a395bd008d00160188059000a012a006c00d005501062048413008101460358052805b01ac0164043839e010a01ac53500a1005601f8014803f007c16d400d8a720032004c00900690196004820c80b300240f4405580120752025c00902b501160048096806f0024157403380d65d049ca805300a9007e0198044802f005c0bf4009826a007c0ed8008803f084400594a30013020c018801f009605fc00b80590206001410893e50d3600dc178832f001209440d880b105aa065c316819c806f007c30e4005802e009c04984f500160a94a358005011a157403288ad1162257445489552d1e57fcbc8850107ce1a1c0aa87a1006d019600594d7060d00dea7d82450525007e01b804b02fe005c03282110016007c03e832d1052320c45394aa803f012c0328211001605fc00b88b1115225548f2801f07cd0196025817f002e4f94a6d869b00620b94014826480c7011c6a3404b8096084464e800a8097074c02585af0d0235c4c39821d29da046a024c00b04210036024800c808b0114006404380860032030c38d0019017e1eb800c8037006c064402580360092000c01b0001017600d841a8017003400d800a80b7269c006405793fa0032029c01b01d5013e062800c809b15ac00640478036029a020c01b09dd00c600d811e805b006c189402180361d7a00ed37d0019006e006801b02ee007400680d7030204d427a8059001a00b402781b30036000c17f85f901ae06040108027006209e407781308063003405d801a805b0034027801b01b20084060802c803b003400e801b00060364010804f05ca09940d982ff026a1b7c19a84f5063600b60ac8278803b1874006801b02ca061a00dc17f0036013c0d9401b8036001400e82e48037006c00680210362035c0c08027013622b48ea802d2faa1144006856b04d20a841dd936c805b014c17f401d801a1cac010809901e60e4c485802d008206c400e804d042201d4a6b88ad23aa396cbea401d801a1cac010809901e60104016804705460e4c48585a1270e042c02b8075006218b400e40578a960ffa026c00d0042084402980d70302094c02681350546564c48181f680a7003433985690c024bb41c9890b000a008413280530ffa4d2c0c8821080a7008400282652bca1bd430e8da3066a084418f958680430084041402d801a00b4027c90d0019011e023800c809b0644020401b8042099400d800c808f0474151827480830484006403b876a0032015c387001900a619995888013))) (q (q (ReplayFast.packedGroup 4 0x594002800d0002213401093230016180c0188001002e1684b3393cd078e3134016938318f231bc42c824a80170004002800d0016000c1ed82ad006e0b2c105882d0b42335c6568111184d001e002800d00022134010801703c207640288007178a2ee45e18859090a2e8a001c601007e0014001854d26be01242d0952f2cd25c1ca944003800a0124002800d0002213401086730c02000c01f80170a8a00c40288033002a007c2e782c2801b001400582110a8a0134000884d0dea017c0238022800300140068031004a009c00d81ab04fe015412c80032ece0ccc00091b103160184010401b800a00ac001801b004a1514254802b801a05fa013c00d004a143c0bf4025800a0122006c00d002e0094116821104ce0142006c025045a08442d08545000a05d4686800d00350096002800a8047016c03b923f00ad00166a380050cfe011a002c165000a00c401c8083004e180c3028d47022600d441481a50c4e599c2c4802500ca01141978022804b001441486270b12599c01382110c0e00e404180c10079001601c8083002e009c30386030c0a351c0898035007606b430a861300560844a9e88ad116247544549839034a0094002959302ba55440c2402b804e180c3028d470226550c1a94027804e005e0958016804f351c08980350a96) (ReplayFast.packedGroup 2 0x1242d0800d0002213401080170c3607840288bc51786081c42987c50bc22e8c285848108920174020801308d600741914003800a001c34080490b42000c0068001109a005ca8a82db109631749379739066e0c9c1958019009e0294028400780060034000884d000a001c10285a10091001e0028049000e)) (q (ReplayFast.packedGroup 1 0x140038681009216840068001109a008400b805116ea0024303862b006232c4413801101fe1444021869b05a209d4014800e8007000c00280070d02) (ReplayFast.packedGroup 0 0x5000215140244001800a012400186110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40987 : (runProg 6 (evenMask 217) (s40987,get4 s40987 0) p40987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h46 h52 h56 h85 h94 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3180 u30 30),(R Z7179 u99 99),(R u1 Z3 1)⟩,⟨Z747,(R Z3980 u8 8),Z747,Z747⟩,⟨(R u27 Z1365 27),(R Z5020 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6538 u104 104),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩⟩,⟨⟨Z185,Z3307,(R (R Z7339 u52 52) u116 116),Z185⟩,⟨(R u65 Z859 65),Z4252,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1540 94),(R Z5460 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u110 (R u108 Z2474 108) 110),(R (R Z6727 u52 52) u116 116),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩⟩,⟨⟨Z455,Z3508,Z7509,Z455⟩,⟨Z1016,Z4528,Z1016,Z1016⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6000 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2762,Z6875,Z2762,Z2762⟩⟩,⟨⟨(R u108 Z609 108),Z3715,(R (R Z7774 u99 99) u104 104),(R u108 Z609 108)⟩,⟨Z1184,(R Z4776 u8 8),Z1184,Z1184⟩,⟨(R u57 Z2083 57),Z6237,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2937 121),Z7029,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u110 (R u94 Z3200 94) 110),Z7212,(R u65 Z33 65)⟩,⟨Z771,(R (R Z4035 u8 8) u56 56),Z771,Z771⟩,⟨(R u91 Z1391 91),(R Z5179 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2375 110),(R Z6584 u99 99),(R u110 Z2375 110),(R u110 Z2375 110)⟩⟩,⟨⟨(R Z272 u38 38),Z3339,(R Z7374 u104 104),(R Z272 u38 38)⟩,⟨Z905,Z4316,Z905,Z905⟩,⟨(R u27 Z1559 27),Z5576,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2551,Z6759,Z2551,Z2551⟩⟩,⟨⟨Z505,Z3566,(R Z7544 u104 104),Z505⟩,⟨(R u85 Z1073 85),Z4592,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6046,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2801,Z6907,Z2801,Z2801⟩⟩,⟨⟨Z660,Z3763,(R (R (R Z7812 u52 52) u104 104) u116 116),Z660⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4852 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6284,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z2954 57),Z7056,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3257,(R (R (R Z7261 u52 52) u99 99) u116 116),(R u65 Z65 65)⟩,⟨Z796,Z4100,Z796,Z796⟩,⟨(R u91 Z1423 91),(R Z5288 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2401,Z2401⟩⟩,⟨⟨Z336,Z3388,Z7408,Z336⟩,⟨Z932,Z4380,Z932,Z932⟩,⟨(R u91 Z1597 91),(R Z5771 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u116 116),Z6794,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3613,(R Z7655 u99 99),(R u91 Z548 91)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4657 u56 56),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1901 101),Z6094,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,Z6941,Z2841,Z2841⟩⟩,⟨⟨(R u94 Z700 94),Z3820,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1246,(R (R Z4898 u8 8) u56 56),Z1246,Z1246⟩,⟨(R Z2222 u99 99),Z6356,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7108,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3283,Z7293,(R u65 Z116 65)⟩,⟨Z816,Z4180,Z816,Z816⟩,⟨(R u94 Z1483 94),(R Z5375 u36 36),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2435,(R (R Z6691 u52 52) u116 116),Z2435,Z2435⟩⟩,⟨⟨Z396,Z3445,(R Z7459 u99 99),Z396⟩,⟨(R u91 Z979 91),(R Z4456 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u94 Z1644 94),Z5851,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u37 Z2706 37),Z6843,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z588 u44 44),Z3645,(R (R (R Z7744 u52 52) u104 104) u116 116),(R Z588 u44 44)⟩,⟨Z1148,(R Z4716 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z6194,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6998,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z3862,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4951,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2266 108),Z6398,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3106 57),(R Z7144 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3184 u30 30) u46 46),Z7188,(R u1 Z10 1)⟩,⟨Z753,(R Z3996 u8 8),Z753,Z753⟩,⟨(R u91 Z1378 91),Z5077,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R (R Z6553 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z189,Z3312,Z7357,Z189⟩,⟨(R u85 (R u65 Z875 65) 85),Z4268,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1544 94),(R Z5470 u36 36),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u57 Z2493 57),Z6732,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z466,Z3514,(R (R Z7527 u52 52) u116 116),Z466⟩,⟨Z1027,Z4544,Z1027,Z1027⟩,⟨Z1759,(R (R Z6016 u52 52) u116 116),Z1759,Z1759⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6880 u52 52) u116 116),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z618,Z3721,(R Z7789 u99 99),Z618⟩,⟨(R u85 Z1189 85),(R Z4783 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,Z6248,Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u110 (R u94 Z3204 94) 110),(R Z7230 u104 104),(R u1 Z37 1)⟩,⟨Z775,(R Z4048 u8 8),Z775,Z775⟩,⟨(R u27 Z1395 27),Z5193,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2379 110),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u110 Z2379 110),(R u110 Z2379 110)⟩⟩,⟨⟨(R Z296 u69 69),Z3353,Z7389,(R Z296 u69 69)⟩,⟨Z909,(R Z4332 u36 36),Z909,Z909⟩,⟨(R u27 Z1566 27),(R Z5639 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2561,Z6763,Z2561,Z2561⟩⟩,⟨⟨Z509,Z3572,Z7559,Z509⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4608 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1882 37),Z6063,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2805,(R (R Z6913 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨(R Z669 u69 69),Z3780,(R Z7816 u104 104),(R Z669 u69 69)⟩,⟨Z1232,(R (R Z4862 u8 8) u36 36),Z1232,Z1232⟩,⟨(R u108 Z2158 108),(R Z6317 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),Z7065,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3262,(R Z7267 u104 104),(R u65 Z69 65)⟩,⟨(R Z803 u8 8),Z4116,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1427 91),Z5329,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R Z6619 u104 104),Z2415,Z2415⟩⟩,⟨⟨(R Z349 u69 69),Z3412,(R (R Z7430 u52 52) u116 116),(R Z349 u69 69)⟩,⟨Z936,Z4400,Z936,Z936⟩,⟨Z1623,(R Z5776 u36 36),Z1623,Z1623⟩,⟨Z2594,(R (R Z6802 u52 52) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z557 91),Z3617,(R Z7664 u104 104),(R u91 Z557 91)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4668,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1938 101),Z6114,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2853,(R Z6950 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u110 Z704 110),Z3830,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1250,(R Z4903 u8 8),Z1250,Z1250⟩,⟨(R u108 Z2254 108),(R Z6368 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7114 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3292,Z7310,(R Z139 u99 99)⟩,⟨Z820,Z4196,Z820,Z820⟩,⟨(R u94 Z1528 94),(R Z5386 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2455,(R (R Z6695 u52 52) u116 116),Z2455,Z2455⟩⟩,⟨⟨(R Z404 u104 104),Z3456,(R Z7466 u104 104),(R Z404 u104 104)⟩,⟨Z990,Z4472,Z990,Z990⟩,⟨Z1649,Z5954,Z1649,Z1649⟩,⟨(R u101 Z2729 101),(R (R Z6848 u99 99) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z592,Z3666,(R (R Z7759 u52 52) u116 116),Z592⟩,⟨Z1158,Z4732,Z1158,Z1158⟩,⟨(R u101 Z1999 101),(R Z6201 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2915 57),(R Z7004 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z728,Z3868,Z728,Z728⟩,⟨(R Z1330 u30 30),Z4971,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2270 108),Z6456,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3117 57),(R Z7151 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u110 Z3192 110),Z7199,(R u65 Z21 65)⟩,⟨Z758,(R (R Z4009 u8 8) u36 36),Z758,Z758⟩,⟨(R u91 Z1382 91),Z5104,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6558,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z193,Z3316,Z7361,Z193⟩,⟨Z890,Z4284,Z890,Z890⟩,⟨(R u94 Z1548 94),(R Z5505 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u121 Z2516 121),(R Z6740 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z478,Z3539,(R Z7534 u99 99),Z478⟩,⟨(R Z1037 u116 116),(R Z4560 u36 36),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1763,Z6024,Z1763,Z1763⟩,⟨Z2781,Z6891,Z2781,Z2781⟩⟩,⟨⟨Z639,Z3750,(R (R (R Z7793 u52 52) u99 99) u116 116),Z639⟩,⟨Z1199,(R (R Z4795 u8 8) u56 56),Z1199,Z1199⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6260 u99 99),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨Z2946,Z7039,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3233,(R Z7248 u99 99),(R u1 Z41 1)⟩,⟨Z780,Z4064,Z780,Z780⟩,⟨(R u27 Z1399 27),Z5202,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2383,(R Z6595 u99 99),Z2383,Z2383⟩⟩,⟨⟨(R Z321 u8 8),Z3375,(R (R Z7394 u52 52) u116 116),(R Z321 u8 8)⟩,⟨Z922,Z4352,Z922,Z922⟩,⟨(R u91 Z1580 91),(R Z5711 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,(R (R Z6775 u52 52) u116 116),Z2574,Z2574⟩⟩,⟨⟨(R u27 Z515 27),Z3578,Z7564,(R u27 Z515 27)⟩,⟨Z1108,Z4624,Z1108,Z1108⟩,⟨(R u101 Z1890 101),(R Z6072 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2824,(R Z6923 u99 99),Z2824,Z2824⟩⟩,⟨⟨Z673,Z3789,(R (R Z7845 u52 52) u116 116),Z673⟩,⟨Z1236,(R (R Z4867 u8 8) u36 36),Z1236,Z1236⟩,⟨(R u110 Z2162 110),Z6332,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2978 121),(R (R Z7078 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z88,Z3267,(R Z7271 u104 104),Z88⟩,⟨Z807,Z4140,Z807,Z807⟩,⟨Z1447,(R Z5342 u36 36),Z1447,Z1447⟩,⟨Z2427,(R Z6626 u104 104),Z2427,Z2427⟩⟩,⟨⟨Z381,Z3432,Z7448,Z381⟩,⟨(R u27 Z951 27),Z4416,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1628 u30 30),(R (R Z5785 u36 36) u56 56),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2618 u52 52),Z6819,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z566,Z3632,(R (R Z7683 u52 52) u116 116),Z566⟩,⟨Z1134,Z4684,Z1134,Z1134⟩,⟨Z1958,(R Z6138 u104 104),Z1958,Z1958⟩,⟨Z2857,Z6958,Z2857,Z2857⟩⟩,⟨⟨(R u94 Z709 94),Z3839,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1254,Z4938,Z1254,Z1254⟩,⟨(R u108 Z2258 108),(R Z6372 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3074 u52 52),(R Z7129 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3297,(R (R Z7316 u52 52) u116 116),(R (R Z164 u8 8) u36 36)⟩,⟨Z825,Z4224,Z825,Z825⟩,⟨(R u94 Z1532 94),Z5400,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2460 u44 44),(R (R Z6700 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z3469,(R (R Z7483 u52 52) u116 116),(R u1 Z415 1)⟩,⟨Z1001,Z4492,Z1001,Z1001⟩,⟨Z1659,Z5964,Z1659,Z1659⟩,⟨(R u101 Z2738 101),(R Z6854 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3691,(R (R Z7763 u52 52) u116 116),(R u108 Z598 108)⟩,⟨(R Z1170 u21 21),(R Z4751 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6214,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2926 57),(R Z7008 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z733,Z3876,Z733,Z733⟩,⟨(R u94 Z1345 94),Z4980,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2275 108),(R (R Z6477 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3137 121),Z7166,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u110 Z3196 110),(R Z7206 u99 99),(R u65 Z26 65)⟩,⟨Z764,(R Z4024 u8 8),Z764,Z764⟩,⟨(R u91 Z1387 91),(R Z5144 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2368 110),(R (R Z6570 u99 99) u104 104),(R u110 Z2368 110),(R u110 Z2368 110)⟩⟩,⟨⟨Z247,Z3322,(R Z7368 u99 99),Z247⟩,⟨Z898,(R Z4300 u56 56),Z898,Z898⟩,⟨(R u94 Z1552 94),Z5536,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2537,Z6752,Z2537,Z2537⟩⟩,⟨⟨Z484,Z3546,(R Z7538 u99 99),Z484⟩,⟨(R Z1041 u116 116),(R (R Z4576 u36 36) u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1788 u36 36),Z6034,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2794,Z6899,Z2794,Z2794⟩⟩,⟨⟨Z644,Z3758,(R (R (R Z7808 u52 52) u104 104) u116 116),Z644⟩,⟨Z1206,(R (R Z4828 u8 8) u36 36),Z1206,Z1206⟩,⟨(R u108 Z2147 108),(R (R Z6277 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2950 57),(R (R Z7049 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3240,Z7255,(R u1 Z45 1)⟩,⟨Z787,Z4080,Z787,Z787⟩,⟨(R u27 Z1403 27),Z5216,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R Z6611 u104 104),Z2392,Z2392⟩⟩,⟨⟨Z326,Z3382,Z7401,Z326⟩,⟨Z928,Z4360,Z928,Z928⟩,⟨(R u91 Z1590 91),Z5737,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2586,Z6783,Z2586,Z2586⟩⟩,⟨⟨(R u27 Z531 27),Z3593,(R (R Z7648 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R u85 Z1122 85),Z4644,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1895 101),(R (R Z6087 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2834,Z6931,Z2834,Z2834⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z3811,(R (R Z7851 u52 52) u116 116),(R (R Z695 u30 30) u46 46)⟩,⟨Z1242,(R (R Z4885 u8 8) u56 56),Z1242,Z1242⟩,⟨(R Z2193 u44 44),(R (R Z6336 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),(R Z7087 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3274,(R (R Z7288 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z811,Z4164,Z811,Z811⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5366,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2431,(R (R Z6676 u52 52) u116 116),Z2431,Z2431⟩⟩,⟨⟨Z387,Z3437,Z7452,Z387⟩,⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1632 u30 30),(R Z5824 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6826,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨Z577,Z3639,(R (R (R Z7737 u52 52) u99 99) u116 116),Z577⟩,⟨(R u94 Z1138 94),Z4700,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1962 37),Z6157,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2894,(R Z6992 u99 99),Z2894,Z2894⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),Z3858,(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4946,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2262 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3094 108),Z7136,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨Z178,Z3301,Z7333,Z178⟩,⟨Z829,(R Z4237 u56 56),Z829,Z829⟩,⟨(R u94 Z1536 94),(R Z5414 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u108 Z2467 108),Z6713,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3486,(R Z7503 u99 99),(R u65 Z441 65)⟩,⟨(R Z1012 u52 52),Z4512,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5996 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6860 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u108 Z604 108),Z3708,Z7768,(R u108 Z604 108)⟩,⟨(R u85 Z1177 85),(R Z4769 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2067 57),Z6224,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R Z7014 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z739,Z3882,Z739,Z739⟩,⟨(R u94 Z1352 94),Z5006,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u37 Z2291 37),(R Z6534 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z7171,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3181 u30 30) u46 46),(R Z7180 u104 104),(R u1 Z5 1)⟩,⟨Z749,(R Z3984 u8 8),Z749,Z749⟩,⟨(R u27 Z1371 27),(R Z5043 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6539 u104 104),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩⟩,⟨⟨Z186,Z3308,Z7340,Z186⟩,⟨(R u85 (R u65 Z862 65) 85),Z4256,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1541 94),(R Z5467 u36 36),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u110 Z2477 110),Z6729,(R u110 Z2477 110),(R u110 Z2477 110)⟩⟩,⟨⟨Z459,Z3509,Z7510,Z459⟩,⟨Z1018,Z4532,Z1018,Z1018⟩,⟨(R (R Z1735 u36 36) u38 38),Z6010,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2771,Z6877,Z2771,Z2771⟩⟩,⟨⟨(R u108 Z610 108),Z3716,(R (R Z7775 u99 99) u104 104),(R u108 Z610 108)⟩,⟨(R u85 Z1186 85),(R Z4777 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2093 121),Z6238,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),Z7030,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u110 Z3201 110),Z7213,(R (R u65 Z34 65) u69 69)⟩,⟨Z772,(R (R Z4036 u8 8) u56 56),Z772,Z772⟩,⟨(R u91 Z1392 91),(R Z5187 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2376 110),(R (R (R Z6585 u52 52) u99 99) u116 116),(R u110 Z2376 110),(R u110 Z2376 110)⟩⟩,⟨⟨Z285,Z3341,(R Z7375 u104 104),Z285⟩,⟨Z906,Z4320,Z906,Z906⟩,⟨(R u27 Z1560 27),Z5607,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,(R (R Z6760 u52 52) u116 116),Z2558,Z2558⟩⟩,⟨⟨Z506,Z3568,(R Z7545 u104 104),Z506⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4596,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6048,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2802,(R Z6908 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R Z665 u69 69),Z3764,(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z665 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4855 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6286,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 Z2955 57),Z7058,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3258,(R Z7262 u99 99),(R u65 Z66 65)⟩,⟨(R Z798 u8 8),Z4104,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1424 91),(R Z5294 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2404,Z2404⟩⟩,⟨⟨Z346,Z3390,Z7424,Z346⟩,⟨Z933,(R Z4384 u36 36),Z933,Z933⟩,⟨(R u91 Z1598 91),(R Z5772 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u116 116),(R Z6797 u99 99),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3614,(R (R (R Z7656 u52 52) u99 99) u116 116),(R u91 Z550 91)⟩,⟨(R u85 Z1127 85),(R Z4659 u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6098,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2842,(R (R Z6942 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u110 Z701 110),Z3823,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1247,(R (R Z4899 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u108 Z2251 108),Z6362,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7109 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3288 u56 56),Z7295,(R u65 Z117 65)⟩,⟨Z817,Z4184,Z817,Z817⟩,⟨(R u85 Z1487 85),(R Z5376 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2443,(R (R Z6692 u52 52) u116 116),Z2443,Z2443⟩⟩,⟨⟨(R Z401 u104 104),Z3446,(R Z7463 u104 104),(R Z401 u104 104)⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1646 94),Z5852,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u37 Z2708 37),(R (R Z6844 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z589 u44 44),Z3651,(R Z7745 u104 104),(R Z589 u44 44)⟩,⟨Z1154,(R Z4720 u56 56),Z1154,Z1154⟩,⟨(R u37 Z1973 37),Z6196,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2909 u104 104),Z6999,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z724,Z3863,Z724,Z724⟩,⟨Z1307,(R Z4962 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2267 108),Z6400,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3111 57),(R Z7147 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3186,Z7192,(R u1 Z15 1)⟩,⟨Z754,(R Z4000 u8 8),Z754,Z754⟩,⟨(R u91 Z1379 91),(R Z5078 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R Z6554 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z190,Z3313,(R (R Z7358 u52 52) u116 116),Z190⟩,⟨Z883,Z4272,Z883,Z883⟩,⟨(R u94 Z1545 94),(R Z5472 u36 36),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u57 Z2497 57),Z6734,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z471,Z3528,Z7528,Z471⟩,⟨Z1029,Z4548,Z1029,Z1029⟩,⟨Z1760,Z6018,Z1760,Z1760⟩,⟨(R Z2778 u38 38),Z6881,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z619,Z3722,(R Z7790 u99 99),Z619⟩,⟨(R u85 Z1190 85),(R Z4784 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2126,Z6254,Z2126,Z2126⟩,⟨(R u121 Z2942 121),Z7034,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,Z7233,(R u1 Z38 1)⟩,⟨Z776,Z4052,Z776,Z776⟩,⟨(R u27 Z1396 27),Z5197,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2380 110),(R Z6590 u99 99),(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨(R Z297 u69 69),Z3359,Z7390,(R Z297 u69 69)⟩,⟨Z911,Z4336,Z911,Z911⟩,⟨(R u27 Z1570 27),(R Z5648 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2563 u52 52),Z6765,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z510,Z3574,(R (R Z7561 u52 52) u116 116),Z510⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4612,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1885 37),(R Z6066 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,Z6916,Z2806,Z2806⟩⟩,⟨⟨(R Z670 u69 69),Z3783,(R Z7817 u104 104),(R Z670 u69 69)⟩,⟨Z1233,(R (R Z4863 u8 8) u36 36),Z1233,Z1233⟩,⟨(R u108 Z2159 108),(R Z6318 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),Z7068,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3263,(R (R (R Z7268 u52 52) u104 104) u116 116),(R u65 Z70 65)⟩,⟨Z804,Z4120,Z804,Z804⟩,⟨(R u91 Z1428 91),(R Z5330 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2417,(R Z6620 u104 104),Z2417,Z2417⟩⟩,⟨⟨(R Z350 u69 69),Z3413,Z7432,(R Z350 u69 69)⟩,⟨(R u27 Z938 27),Z4404,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1624,(R Z5778 u36 36),Z1624,Z1624⟩,⟨Z2606,Z6803,Z2606,Z2606⟩⟩,⟨⟨(R u91 Z558 91),Z3618,(R Z7665 u104 104),(R u91 Z558 91)⟩,⟨(R u85 Z1131 85),Z4672,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6116,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2854,(R Z6951 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u94 Z705 94),Z3833,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1251,(R Z4917 u56 56),Z1251,Z1251⟩,⟨(R u108 Z2255 108),(R Z6369 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7115,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z141,Z3293,(R Z7311 u99 99),Z141⟩,⟨Z822,Z4212,Z822,Z822⟩,⟨(R u94 Z1529 94),(R Z5393 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R Z6696 u52 52) u116 116),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩⟩,⟨⟨(R Z405 u104 104),Z3458,(R Z7467 u104 104),(R Z405 u104 104)⟩,⟨Z992,(R Z4476 u36 36),Z992,Z992⟩,⟨Z1651,Z5956,Z1651,Z1651⟩,⟨(R u101 Z2732 101),(R Z6851 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z593,Z3670,Z7760,Z593⟩,⟨Z1167,(R Z4734 u8 8),Z1167,Z1167⟩,⟨(R u101 Z2000 101),(R Z6202 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2917 57),(R (R (R Z7005 u52 52) u99 99) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z729,Z3873,Z729,Z729⟩,⟨Z1331,Z4972,Z1331,Z1331⟩,⟨(R u108 Z2271 108),(R Z6461 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3118 57),(R (R Z7163 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z3193 94),Z7201,(R u65 Z22 65)⟩,⟨Z759,(R (R Z4012 u8 8) u36 36),Z759,Z759⟩,⟨(R u91 Z1383 91),Z5107,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2362 110),Z6562,(R u110 Z2362 110),(R u110 Z2362 110)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3317,(R (R Z7362 u99 99) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z892,Z4288,Z892,Z892⟩,⟨(R u94 Z1549 94),Z5510,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u121 Z2519 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z480,Z3540,(R (R (R Z7535 u52 52) u99 99) u116 116),Z480⟩,⟨(R Z1038 u116 116),(R Z4564 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1782,Z6026,Z1782,Z1782⟩,⟨Z2784,(R Z6893 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z640,Z3752,(R Z7794 u99 99),Z640⟩,⟨Z1201,(R (R Z4809 u8 8) u56 56),Z1201,Z1201⟩,⟨(R Z2141 u44 44),(R Z6262 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2947 57),Z7041,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3234,(R Z7249 u104 104),(R u1 Z42 1)⟩,⟨Z781,Z4068,Z781,Z781⟩,⟨(R u27 Z1400 27),(R Z5204 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2386,(R Z6598 u99 99),Z2386,Z2386⟩⟩,⟨⟨(R Z322 u8 8),Z3376,Z7395,(R Z322 u8 8)⟩,⟨Z923,(R Z4353 u56 56),Z923,Z923⟩,⟨(R u91 Z1584 91),(R Z5714 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,Z6776,Z2577,Z2577⟩⟩,⟨⟨(R u27 Z518 27),Z3579,(R Z7643 u99 99),(R u27 Z518 27)⟩,⟨Z1111,Z4632,Z1111,Z1111⟩,⟨(R u101 Z1891 101),Z6082,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2827 u56 56),(R Z6924 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z676,Z3791,Z7848,Z676⟩,⟨Z1237,(R (R Z4872 u8 8) u56 56),Z1237,Z1237⟩,⟨Z2163,(R (R Z6333 u52 52) u116 116),Z2163,Z2163⟩,⟨(R u121 Z2979 121),Z7083,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3268,(R (R Z7283 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z808,Z4148,Z808,Z808⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5359 u56 56),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2428,(R Z6628 u104 104),Z2428,Z2428⟩⟩,⟨⟨Z382,Z3433,(R (R Z7449 u52 52) u116 116),Z382⟩,⟨(R u27 Z954 27),Z4420,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1629 u30 30),(R Z5787 u36 36),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6821 u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨Z567,Z3633,(R (R Z7684 u52 52) u116 116),Z567⟩,⟨(R u94 Z1135 94),Z4688,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1959 37),(R (R Z6153 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z6972,Z2858,Z2858⟩⟩,⟨⟨(R u110 Z710 110),Z3840,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4941,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2259 108),Z6381,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7132,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3298,Z7317,(R (R Z166 u8 8) u36 36)⟩,⟨Z826,Z4228,Z826,Z826⟩,⟨(R u94 Z1533 94),(R Z5404 u56 56),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6702,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩⟩,⟨⟨Z429,Z3472,(R (R Z7484 u52 52) u116 116),Z429⟩,⟨Z1003,(R Z4500 u56 56),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5974,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2740 101),(R Z6855 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z600 108),Z3694,(R (R Z7764 u52 52) u116 116),(R u108 Z600 108)⟩,⟨Z1173,(R (R Z4758 u8 8) u36 36),Z1173,Z1173⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6218 u52 52) u116 116),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R Z7011 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z734,Z3879,Z734,Z734⟩,⟨Z1347,Z4988,Z1347,Z1347⟩,⟨Z2276,(R (R Z6478 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u121 Z3138 121),(R (R Z7167 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u94 Z3197 94),(R Z7207 u104 104),(R u65 Z27 65)⟩,⟨Z765,(R Z4028 u8 8),Z765,Z765⟩,⟨(R u91 Z1388 91),(R Z5156 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2371 110),(R (R Z6571 u99 99) u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3327,(R Z7369 u99 99),(R (R Z269 u8 8) u38 38)⟩,⟨Z899,Z4304,Z899,Z899⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨Z2541,Z6754,Z2541,Z2541⟩⟩,⟨⟨Z485,Z3550,(R Z7541 u104 104),Z485⟩,⟨(R u85 Z1069 85),(R Z4580 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1789 u36 36),Z6036,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2795,Z6900,Z2795,Z2795⟩⟩,⟨⟨Z645,Z3759,(R Z7809 u104 104),Z645⟩,⟨Z1212,(R Z4835 u8 8),Z1212,Z1212⟩,⟨(R u110 Z2148 110),(R (R Z6278 u52 52) u116 116),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2951 57),Z7050,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3245,Z7256,(R u65 Z62 65)⟩,⟨Z789,(R Z4084 u36 36),Z789,Z789⟩,⟨(R u27 Z1404 27),(R Z5218 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2394,(R Z6612 u104 104),Z2394,Z2394⟩⟩,⟨⟨Z331,Z3384,(R Z7403 u104 104),Z331⟩,⟨Z929,Z4364,Z929,Z929⟩,⟨(R u91 Z1591 91),Z5742,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2587,(R Z6785 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u91 Z541 91),Z3594,Z7649,(R u91 Z541 91)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4648,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1896 101),(R (R Z6088 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2837,Z6932,Z2837,Z2837⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z3813,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1243,(R Z4888 u8 8),Z1243,Z1243⟩,⟨(R Z2195 u44 44),Z6338,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2998,Z7090,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3276,(R (R Z7289 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z812,Z4168,Z812,Z812⟩,⟨(R u94 Z1476 94),(R Z5369 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2432,Z6681,Z2432,Z2432⟩⟩,⟨⟨Z390,Z3439,(R (R Z7453 u99 99) u104 104),Z390⟩,⟨(R u91 Z971 91),Z4444,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,Z5829,Z1640,Z1640⟩,⟨(R Z2646 u99 99),Z6827,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z579,Z3641,(R Z7739 u99 99),Z579⟩,⟨(R u94 Z1139 94),Z4704,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1969 37),Z6159,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2900,(R Z6993 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u94 Z714 94),Z3859,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4948 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2263 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3097 108),(R (R Z7137 u99 99) u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨Z179,Z3303,(R Z7334 u99 99),Z179⟩,⟨Z830,(R Z4240 u56 56),Z830,Z830⟩,⟨(R u94 Z1537 94),(R Z5421 u36 36),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u108 Z2468 108),Z6714,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u65 Z443 65),Z3489,(R Z7504 u104 104),(R u65 Z443 65)⟩,⟨(R Z1013 u52 52),(R Z4516 u36 36),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5997 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R Z6861 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z605,Z3710,(R (R Z7771 u99 99) u104 104),Z605⟩,⟨(R u85 Z1178 85),(R Z4771 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2070 57),Z6226,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2934 121),(R Z7015 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z740,Z3886,Z740,Z740⟩,⟨Z1357,Z5011,Z1357,Z1357⟩,⟨(R u37 Z2294 37),(R Z6535 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3155,Z7172,Z3155,Z3155⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3182 u30 30) u46 46),(R (R Z7184 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z751,(R Z3988 u8 8),Z751,Z751⟩,⟨(R u27 Z1372 27),(R Z5052 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6540 u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩⟩,⟨⟨Z187,Z3310,(R Z7353 u99 99),Z187⟩,⟨(R u65 Z866 65),Z4260,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1542 94),(R Z5468 u36 36),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u108 Z2480 108),Z6730,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z460,Z3510,(R Z7522 u99 99),Z460⟩,⟨Z1021,Z4536,Z1021,Z1021⟩,⟨(R Z1737 u38 38),(R (R Z6013 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6878 u52 52) u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3718,(R (R (R Z7787 u52 52) u99 99) u116 116),(R u108 Z611 108)⟩,⟨(R u85 Z1187 85),(R Z4778 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),Z6245,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z3202 94),Z7228,Z35⟩,⟨Z773,(R Z4040 u8 8),Z773,Z773⟩,⟨(R u91 Z1393 91),(R Z5188 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2377 110),(R (R (R Z6586 u52 52) u99 99) u116 116),(R u110 Z2377 110),(R u110 Z2377 110)⟩⟩,⟨⟨Z287,Z3351,(R Z7376 u104 104),Z287⟩,⟨Z907,Z4328,Z907,Z907⟩,⟨(R u27 Z1564 27),(R Z5611 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2559,Z6761,Z2559,Z2559⟩⟩,⟨⟨Z507,Z3569,(R (R Z7557 u52 52) u116 116),Z507⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4600,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6061,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,(R Z6909 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z666 u69 69),Z3776,(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z666 u69 69)⟩,⟨Z1229,(R Z4858 u8 8),Z1229,Z1229⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6293,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u57 Z2956 57),(R Z7060 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3259,(R Z7263 u99 99),(R u65 Z67 65)⟩,⟨(R Z799 u8 8),(R Z4108 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1425 91),(R Z5317 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,(R Z6617 u104 104),Z2406,Z2406⟩⟩,⟨⟨(R Z347 u69 69),Z3401,(R Z7426 u104 104),(R Z347 u69 69)⟩,⟨Z934,Z4388,Z934,Z934⟩,⟨Z1606,(R Z5773 u36 36),Z1606,Z1606⟩,⟨Z2592,(R Z6798 u104 104),Z2592,Z2592⟩⟩,⟨⟨(R u91 Z554 91),Z3615,(R Z7659 u99 99),(R u91 Z554 91)⟩,⟨(R u85 Z1128 85),(R Z4660 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6100,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2850,Z6945,Z2850,Z2850⟩⟩,⟨⟨Z702,Z3824,Z702,Z702⟩,⟨Z1248,(R (R Z4900 u8 8) u56 56),Z1248,Z1248⟩,⟨(R u108 Z2252 108),Z6364,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7110 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3289 u56 56),(R (R Z7303 u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z818,Z4188,Z818,Z818⟩,⟨(R u85 Z1493 85),(R Z5379 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2444,(R (R Z6693 u52 52) u116 116),Z2444,Z2444⟩⟩,⟨⟨(R Z402 u104 104),Z3449,(R (R (R Z7464 u52 52) u104 104) u116 116),(R Z402 u104 104)⟩,⟨Z985,Z4464,Z985,Z985⟩,⟨(R u94 Z1647 94),(R Z5858 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u37 Z2712 37),Z6846,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z590 u44 44),Z3661,(R Z7746 u104 104),(R Z590 u44 44)⟩,⟨Z1155,Z4724,Z1155,Z1155⟩,⟨(R u37 Z1974 37),(R Z6198 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7000,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z726,Z3864,Z726,Z726⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨(R u108 Z2268 108),Z6453,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u110 Z3187 110),(R Z7194 u104 104),(R u1 Z18 1)⟩,⟨Z755,(R Z4004 u8 8),Z755,Z755⟩,⟨(R u91 Z1380 91),(R Z5084 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R (R Z6555 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z191,Z3314,Z7359,Z191⟩,⟨Z884,(R Z4276 u36 36),Z884,Z884⟩,⟨(R u94 Z1546 94),(R Z5490 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u57 Z2499 57),Z6736,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z472,Z3530,Z7530,Z472⟩,⟨Z1032,Z4552,Z1032,Z1032⟩,⟨Z1761,Z6020,Z1761,Z1761⟩,⟨(R (R Z2779 u38 38) u56 56),Z6882,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z621,Z3724,(R (R (R Z7791 u52 52) u99 99) u116 116),Z621⟩,⟨Z1193,(R (R Z4789 u8 8) u36 36),Z1193,Z1193⟩,⟨Z2137,Z6256,Z2137,Z2137⟩,⟨(R u121 Z2943 121),Z7035,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3219,(R (R Z7234 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z777,Z4056,Z777,Z777⟩,⟨(R u27 Z1397 27),(R Z5198 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2381 110),(R Z6593 u99 99),(R u110 Z2381 110),(R u110 Z2381 110)⟩⟩,⟨⟨(R Z298 u69 69),Z3372,(R (R Z7392 u52 52) u116 116),(R Z298 u69 69)⟩,⟨Z918,Z4344,Z918,Z918⟩,⟨(R u27 Z1571 27),(R Z5649 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2565 u52 52),Z6769,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z511,Z3575,(R (R Z7562 u52 52) u116 116),Z511⟩,⟨Z1095,Z4616,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6068 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2817,Z6918,Z2817,Z2817⟩⟩,⟨⟨Z671,Z3784,(R (R Z7843 u52 52) u116 116),Z671⟩,⟨Z1234,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1234,Z1234⟩,⟨(R u110 Z2160 110),(R Z6319 u104 104),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2976 121),Z7072,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3264,(R Z7269 u104 104),(R u65 Z71 65)⟩,⟨Z805,Z4128,Z805,Z805⟩,⟨(R u91 Z1429 91),Z5339,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,(R Z6622 u104 104),Z2418,Z2418⟩⟩,⟨⟨(R Z352 u69 69),Z3415,(R Z7444 u99 99),(R Z352 u69 69)⟩,⟨(R u27 Z941 27),(R Z4408 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,(R Z5782 u36 36),Z1626,Z1626⟩,⟨Z2613,Z6804,Z2613,Z2613⟩⟩,⟨⟨Z560,Z3619,(R (R Z7678 u52 52) u116 116),Z560⟩,⟨(R u94 Z1132 94),Z4676,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6130,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2855,(R (R Z6955 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u110 Z706 110),Z3835,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1252,Z4921,Z1252,Z1252⟩,⟨(R u108 Z2256 108),(R Z6370 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3052,Z7116,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3294,(R Z7312 u104 104),(R Z162 u8 8)⟩,⟨Z823,(R Z4216 u36 36),Z823,Z823⟩,⟨(R u94 Z1530 94),Z5398,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2457 u44 44) u46 46),(R (R Z6697 u52 52) u116 116),(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩⟩,⟨⟨Z406,Z3460,(R (R Z7479 u52 52) u116 116),Z406⟩,⟨Z995,Z4484,Z995,Z995⟩,⟨Z1652,Z5958,Z1652,Z1652⟩,⟨(R u101 Z2734 101),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z595 108),Z3689,Z7761,(R u108 Z595 108)⟩,⟨Z1168,(R Z4735 u8 8),Z1168,Z1168⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6203 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u57 Z2924 57),(R Z7006 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z731,Z3874,Z731,Z731⟩,⟨(R Z1332 u30 30),Z4973,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u108 Z2272 108),(R Z6462 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3132 121),Z7164,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u110 (R u94 Z3194 94) 110),Z7203,(R u65 Z23 65)⟩,⟨Z760,(R Z4016 u8 8),Z760,Z760⟩,⟨(R u91 Z1384 91),(R Z5111 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2365 110),Z6566,(R u110 Z2365 110),(R u110 Z2365 110)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3319,(R (R (R Z7366 u52 52) u99 99) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨Z894,Z4292,Z894,Z894⟩,⟨(R u94 Z1550 94),Z5520,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u121 Z2523 121),Z6745,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z481,Z3543,(R Z7536 u99 99),Z481⟩,⟨(R Z1039 u116 116),(R Z4568 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1786 u36 36),Z6028,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2790,(R (R Z6897 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z642,Z3754,(R Z7795 u99 99),Z642⟩,⟨Z1202,(R (R Z4816 u8 8) u36 36),Z1202,Z1202⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6264 u104 104),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2948 57),Z7043,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3236,(R (R Z7253 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z783,Z4072,Z783,Z783⟩,⟨(R u27 Z1401 27),Z5205,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R Z6600 u99 99),Z2388,Z2388⟩⟩,⟨⟨(R Z323 u8 8),Z3378,Z7397,(R Z323 u8 8)⟩,⟨Z924,(R Z4355 u56 56),Z924,Z924⟩,⟨(R u91 Z1585 91),(R Z5716 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z6778,Z2584,Z2584⟩⟩,⟨⟨(R u27 Z522 27),Z3589,(R Z7644 u104 104),(R u27 Z522 27)⟩,⟨Z1114,(R Z4636 u56 56),Z1114,Z1114⟩,⟨(R u101 Z1892 101),(R (R Z6085 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2829 u56 56),(R (R Z6928 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z682,Z3792,(R (R Z7849 u52 52) u116 116),Z682⟩,⟨Z1240,(R Z4876 u8 8),Z1240,Z1240⟩,⟨Z2170,(R (R Z6334 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7085,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3270,Z7284,(R u1 Z90 1)⟩,⟨Z809,(R Z4152 u36 36),Z809,Z809⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5363 u36 36),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2429,(R (R Z6673 u52 52) u116 116),Z2429,Z2429⟩⟩,⟨⟨Z384,Z3434,Z7450,Z384⟩,⟨(R u91 Z964 91),Z4428,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1630 u30 30),(R Z5788 u36 36),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2642 u116 116),Z6824,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z570,Z3635,(R (R Z7733 u99 99) u104 104),Z570⟩,⟨(R u94 Z1136 94),Z4692,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1960 37),(R (R Z6154 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2887,(R Z6974 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u94 Z711 94),Z3841,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4942 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2260 108),(R (R Z6385 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7133 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3299,Z7318,(R (R Z167 u8 8) u36 36)⟩,⟨Z827,Z4232,Z827,Z827⟩,⟨(R u94 Z1534 94),(R Z5412 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u110 Z2464 110),Z6710,(R u110 Z2464 110),(R u110 Z2464 110)⟩⟩,⟨⟨(R u65 Z434 65),Z3479,(R (R Z7485 u52 52) u116 116),(R u65 Z434 65)⟩,⟨Z1006,Z4504,Z1006,Z1006⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5990,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6858 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z602,Z3696,(R (R Z7765 u52 52) u116 116),Z602⟩,⟨(R u85 Z1175 85),(R (R Z4764 u8 8) u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6220 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,⟨(R u94 Z1350 94),Z5004,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u37 Z2287 37),(R (R Z6480 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3142 121),(R (R Z7168 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u110 Z3198 110),Z7210,(R u65 Z31 65)⟩,⟨Z768,(R Z4032 u8 8),Z768,Z768⟩,⟨(R u91 Z1389 91),(R Z5168 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2372 110),(R (R Z6572 u99 99) u104 104),(R u110 Z2372 110),(R u110 Z2372 110)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3331,(R Z7372 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z901,Z4308,Z901,Z901⟩,⟨(R u27 Z1554 27),(R Z5545 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,(R Z6755 u99 99),Z2547,Z2547⟩⟩,⟨⟨Z498,Z3563,(R (R (R Z7542 u52 52) u104 104) u116 116),Z498⟩,⟨(R u85 Z1070 85),(R Z4584 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1791,Z6038,Z1791,Z1791⟩,⟨Z2797,Z6901,Z2797,Z2797⟩⟩,⟨⟨Z647,Z3760,(R Z7810 u104 104),Z647⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4837 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u110 Z2150 110),(R (R Z6280 u52 52) u116 116),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2952 57),Z7051,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3247,(R (R Z7257 u99 99) u104 104),(R u65 Z63 65)⟩,⟨Z790,Z4088,Z790,Z790⟩,⟨(R u91 Z1421 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2395,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2395,Z2395⟩⟩,⟨⟨Z332,Z3385,Z7406,Z332⟩,⟨Z930,Z4368,Z930,Z930⟩,⟨(R u91 Z1592 91),(R Z5760 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u116 116),(R (R Z6789 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3595,Z7650,(R u91 Z544 91)⟩,⟨(R u85 Z1124 85),Z4652,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1898 101),Z6090,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2839,Z6936,Z2839,Z2839⟩⟩,⟨⟨Z698,Z3816,Z698,Z698⟩,⟨Z1244,(R (R Z4890 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u108 Z2197 108),Z6342,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7091 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3277,Z7290,(R u1 Z101 1)⟩,⟨Z813,Z4172,Z813,Z813⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5372,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2433,(R (R Z6689 u52 52) u116 116),Z2433,Z2433⟩⟩,⟨⟨Z391,Z3441,(R (R (R Z7457 u52 52) u99 99) u116 116),Z391⟩,⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1642,(R Z5839 u56 56),Z1642,Z1642⟩,⟨Z2700,(R Z6839 u99 99),Z2700,Z2700⟩⟩,⟨⟨Z582,Z3642,(R Z7740 u99 99),Z582⟩,⟨Z1140,Z4708,Z1140,Z1140⟩,⟨(R u37 Z1970 37),Z6160,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6996,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u110 Z715 110),Z3860,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4949,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2264 108),Z6390,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3100 u116 116),(R Z7140 u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨Z180,Z3304,(R Z7335 u104 104),Z180⟩,⟨(R u1 Z840 1),Z4244,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1538 94),(R Z5439 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2471,(R Z6722 u99 99),Z2471,Z2471⟩⟩,⟨⟨(R u65 Z447 65),Z3491,Z7507,(R u65 Z447 65)⟩,⟨(R Z1014 u52 52),Z4520,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,(R Z5998 u104 104),Z1712,Z1712⟩,⟨Z2758,(R Z6862 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u108 Z606 108),Z3712,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u108 Z606 108)⟩,⟨Z1180,(R (R Z4774 u8 8) u36 36),Z1180,Z1180⟩,⟨(R u57 Z2074 57),Z6230,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2935 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z742,Z3891,Z742,Z742⟩,⟨(R u27 Z1363 27),(R Z5015 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2296 37),(R Z6536 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3158,Z7174,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3183 u30 30) u46 46),Z7187,(R u1 Z9 1)⟩,⟨Z752,(R Z3992 u8 8),Z752,Z752⟩,⟨(R u27 Z1377 27),(R Z5069 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6550,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩⟩,⟨⟨Z188,Z3311,(R Z7354 u104 104),Z188⟩,⟨(R u85 (R u65 Z868 65) 85),Z4264,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1543 94),(R (R Z5469 u36 36) u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u57 Z2490 57),Z6731,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z463,Z3512,(R Z7523 u104 104),Z463⟩,⟨Z1026,(R Z4540 u56 56),Z1026,Z1026⟩,⟨Z1752,(R (R Z6014 u52 52) u116 116),Z1752,Z1752⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6879 u52 52) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z612,Z3719,(R Z7788 u99 99),Z612⟩,⟨(R u85 Z1188 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2112,Z6247,Z2112,Z2112⟩,⟨(R u121 Z2940 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u110 (R u94 Z3203 94) 110),(R Z7229 u99 99),(R u1 Z36 1)⟩,⟨Z774,(R Z4044 u8 8),Z774,Z774⟩,⟨Z1394,(R Z5189 u56 56),Z1394,Z1394⟩,⟨(R u110 Z2378 110),(R (R (R Z6587 u52 52) u99 99) u116 116),(R u110 Z2378 110),(R u110 Z2378 110)⟩⟩,⟨⟨(R Z295 u69 69),Z3352,(R (R Z7388 u52 52) u116 116),(R Z295 u69 69)⟩,⟨Z908,(R Z4329 u36 36),Z908,Z908⟩,⟨(R u27 Z1565 27),(R Z5616 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2560,Z6762,Z2560,Z2560⟩⟩,⟨⟨Z508,Z3570,Z7558,Z508⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4604,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z6062,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2804,Z6912,Z2804,Z2804⟩⟩,⟨⟨(R Z668 u69 69),Z3778,(R Z7815 u104 104),(R Z668 u69 69)⟩,⟨Z1231,(R (R Z4861 u8 8) u36 36),Z1231,Z1231⟩,⟨(R u108 Z2157 108),Z6310,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3260,(R Z7264 u99 99),(R u65 Z68 65)⟩,⟨(R Z801 u8 8),Z4112,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1426 91),(R Z5323 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R Z6618 u104 104),Z2414,Z2414⟩⟩,⟨⟨(R Z348 u69 69),Z3408,Z7429,(R Z348 u69 69)⟩,⟨Z935,Z4396,Z935,Z935⟩,⟨Z1614,(R (R Z5775 u36 36) u56 56),Z1614,Z1614⟩,⟨(R Z2593 u116 116),Z6801,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3616,(R (R (R Z7663 u52 52) u104 104) u116 116),(R u91 Z555 91)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4664,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1937 101),Z6108,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2852,Z6949,Z2852,Z2852⟩⟩,⟨⟨(R u94 Z703 94),Z3825,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1249,(R Z4902 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2253 108),(R Z6366 u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7113,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3291,Z7308,(R u65 Z126 65)⟩,⟨Z819,Z4192,Z819,Z819⟩,⟨(R u94 Z1527 94),(R Z5381 u36 36),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2445,(R (R Z6694 u52 52) u116 116),Z2445,Z2445⟩⟩,⟨⟨(R Z403 u104 104),Z3452,(R Z7465 u104 104),(R Z403 u104 104)⟩,⟨Z989,Z4468,Z989,Z989⟩,⟨(R u94 Z1648 94),(R Z5922 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u37 Z2714 37),Z6847,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z591 u44 44),Z3663,(R Z7747 u104 104),(R Z591 u44 44)⟩,⟨Z1156,Z4728,Z1156,Z1156⟩,⟨(R u101 Z1998 101),(R Z6200 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7001 u99 99) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z727,Z3866,Z727,Z727⟩,⟨(R Z1329 u30 30),Z4968,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2269 108),Z6455,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3116 57),(R Z7149 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u94 Z3188 94),(R (R Z7198 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z757,(R Z4008 u8 8),Z757,Z757⟩,⟨(R u91 Z1381 91),(R Z5098 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R (R Z6556 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z192,Z3315,Z7360,Z192⟩,⟨Z887,Z4280,Z887,Z887⟩,⟨(R u94 Z1547 94),(R Z5504 u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u57 Z2503 57),Z6738,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z475,Z3538,(R (R Z7531 u99 99) u104 104),Z475⟩,⟨Z1036,(R Z4556 u36 36),Z1036,Z1036⟩,⟨Z1762,Z6022,Z1762,Z1762⟩,⟨Z2780,Z6887,Z2780,Z2780⟩⟩,⟨⟨Z622,Z3739,(R (R (R Z7792 u52 52) u99 99) u116 116),Z622⟩,⟨Z1194,(R Z4793 u8 8),Z1194,Z1194⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6258 u99 99),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2945 121),Z7036,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3232,Z7235,(R u1 Z40 1)⟩,⟨Z778,Z4060,Z778,Z778⟩,⟨(R u27 Z1398 27),Z5201,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R Z6594 u99 99),Z2382,Z2382⟩⟩,⟨⟨Z300,Z3373,(R (R Z7393 u52 52) u116 116),Z300⟩,⟨Z921,Z4348,Z921,Z921⟩,⟨(R u27 Z1572 27),(R Z5671 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,(R Z6771 u104 104),Z2573,Z2573⟩⟩,⟨⟨Z512,Z3577,(R (R Z7563 u52 52) u116 116),Z512⟩,⟨Z1107,Z4620,Z1107,Z1107⟩,⟨(R u101 Z1889 101),(R Z6070 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2819,Z6922,Z2819,Z2819⟩⟩,⟨⟨Z672,Z3786,(R (R Z7844 u52 52) u116 116),Z672⟩,⟨Z1235,(R (R Z4865 u8 8) u36 36),Z1235,Z1235⟩,⟨(R u110 Z2161 110),(R Z6320 u104 104),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2977 121),(R Z7074 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z87,Z3265,(R Z7270 u104 104),Z87⟩,⟨Z806,Z4132,Z806,Z806⟩,⟨(R u91 Z1430 91),Z5341,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,(R Z6624 u104 104),Z2424,Z2424⟩⟩,⟨⟨Z380,Z3417,(R Z7445 u104 104),Z380⟩,⟨(R u27 Z945 27),Z4412,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1627 u30 30),(R (R Z5784 u36 36) u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2616 u52 52),Z6805,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z565,Z3620,(R (R Z7682 u52 52) u116 116),Z565⟩,⟨Z1133,(R Z4680 u56 56),Z1133,Z1133⟩,⟨(R u101 Z1941 101),Z6132,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2856,Z6957,Z2856,Z2856⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z3837,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z1253,(R Z4933 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2257 108),(R Z6371 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7128 u99 99),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3295,Z7315,(R (R Z163 u8 8) u36 36)⟩,⟨Z824,Z4220,Z824,Z824⟩,⟨(R u94 Z1531 94),(R Z5399 u56 56),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R Z6698 u52 52) u116 116),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨(R u1 Z411 1),Z3465,Z7481,(R u1 Z411 1)⟩,⟨Z1000,Z4488,Z1000,Z1000⟩,⟨Z1657,Z5962,Z1657,Z1657⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6853 u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z596,Z3690,Z7762,Z596⟩,⟨(R Z1169 u21 21),(R (R Z4747 u8 8) u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6204 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2925 57),(R Z7007 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z732,Z3875,Z732,Z732⟩,⟨(R u94 Z1344 94),Z4978,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2274 108),(R Z6463 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3136 121),Z7165,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3195,Z7205,(R u65 Z25 65)⟩,⟨Z761,(R Z4020 u8 8),Z761,Z761⟩,⟨(R u91 Z1385 91),(R Z5134 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2367 110),(R (R Z6569 u99 99) u104 104),(R u110 Z2367 110),(R u110 Z2367 110)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3321,(R Z7367 u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨Z896,Z4296,Z896,Z896⟩,⟨(R u94 Z1551 94),Z5529,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u121 Z2529 121),Z6750,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z483,Z3545,(R Z7537 u99 99),Z483⟩,⟨(R Z1040 u116 116),(R Z4572 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1787 u36 36),Z6030,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2792,Z6898,Z2792,Z2792⟩⟩,⟨⟨Z643,Z3756,(R Z7796 u99 99),Z643⟩,⟨Z1203,(R Z4827 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2145 108),Z6276,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2949 57),(R Z7045 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3239,Z7254,(R u1 Z44 1)⟩,⟨Z784,Z4076,Z784,Z784⟩,⟨(R u27 Z1402 27),Z5209,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R Z6610 u104 104),Z2389,Z2389⟩⟩,⟨⟨(R Z324 u8 8),Z3380,Z7399,(R Z324 u8 8)⟩,⟨Z927,(R Z4356 u56 56),Z927,Z927⟩,⟨(R u91 Z1586 91),Z5736,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z6781,Z2585,Z2585⟩⟩,⟨⟨(R u27 Z528 27),Z3591,Z7647,(R u27 Z528 27)⟩,⟨(R (R Z1117 u21 21) u30 30),Z4640,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u101 Z1894 101),(R (R Z6086 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2830 u56 56),Z6929,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z3810,(R (R Z7850 u52 52) u116 116),(R (R Z694 u30 30) u46 46)⟩,⟨Z1241,(R Z4882 u8 8),Z1241,Z1241⟩,⟨Z2181,(R (R Z6335 u52 52) u116 116),Z2181,Z2181⟩,⟨(R u121 Z2981 121),(R Z7086 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3271,(R (R Z7287 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z810,Z4156,Z810,Z810⟩,⟨(R Z1470 u30 30),Z5365,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,(R (R Z6674 u52 52) u116 116),Z2430,Z2430⟩⟩,⟨⟨Z385,Z3436,Z7451,Z385⟩,⟨(R u91 Z967 91),(R Z4432 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1631,(R Z5813 u56 56),Z1631,Z1631⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6825 u52 52) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨Z576,Z3637,(R Z7736 u99 99),Z576⟩,⟨Z1137,(R Z4696 u56 56),Z1137,Z1137⟩,⟨(R u37 Z1961 37),(R (R Z6156 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,(R (R Z6978 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R u110 Z712 110),Z3854,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4945,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2261 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3090 108),Z7134,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨Z172,Z3300,Z7319,Z172⟩,⟨Z828,Z4236,Z828,Z828⟩,⟨(R u94 Z1535 94),(R Z5413 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u110 Z2465 110),Z6712,(R u110 Z2465 110),(R u110 Z2465 110)⟩⟩,⟨⟨(R u65 Z437 65),Z3483,Z7502,(R u65 Z437 65)⟩,⟨(R Z1011 u52 52),Z4508,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5994 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z603,Z3707,Z7767,Z603⟩,⟨(R u85 Z1176 85),(R Z4768 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6222,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),(R Z7013 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z738,Z3881,Z738,Z738⟩,⟨(R u94 Z1351 94),Z5005,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u37 Z2290 37),(R Z6533 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3143 121),(R (R Z7169 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u94 Z3199 94),(R (R Z7211 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z770,(R (R Z4033 u8 8) u56 56),Z770,Z770⟩,⟨(R u91 Z1390 91),(R Z5174 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2374 110),(R Z6582 u99 99),(R u110 Z2374 110),(R u110 Z2374 110)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3337,(R (R (R Z7373 u52 52) u104 104) u116 116),(R (R Z271 u8 8) u38 38)⟩,⟨Z904,Z4312,Z904,Z904⟩,⟨(R u27 Z1558 27),(R Z5550 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2548,(R Z6756 u104 104),Z2548,Z2548⟩⟩,⟨⟨Z501,Z3564,(R Z7543 u104 104),Z501⟩,⟨(R u85 Z1072 85),(R Z4588 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u108 Z1859 108),Z6042,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2800,Z6903,Z2800,Z2800⟩⟩,⟨⟨Z656,Z3762,(R Z7811 u104 104),Z656⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4845 u8 8) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2152,Z6282,Z2152,Z2152⟩,⟨(R u57 Z2953 57),Z7054,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3251,(R Z7260 u99 99),(R u65 Z64 65)⟩,⟨Z793,Z4096,Z793,Z793⟩,⟨(R u91 Z1422 91),(R Z5276 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2398,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2398,Z2398⟩⟩,⟨⟨Z334,Z3386,(R (R Z7407 u52 52) u116 116),Z334⟩,⟨Z931,Z4372,Z931,Z931⟩,⟨(R u91 Z1596 91),(R Z5767 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2589 u116 116),Z6790,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3596,(R (R Z7652 u99 99) u104 104),(R u91 Z546 91)⟩,⟨(R u85 Z1125 85),Z4656,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1899 101),Z6092,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2840,(R Z6938 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z699,Z3817,Z699,Z699⟩,⟨Z1245,(R (R Z4894 u8 8) u56 56),Z1245,Z1245⟩,⟨(R u108 Z2203 108),Z6348,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7092,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3280,Z7292,(R u65 Z115 65)⟩,⟨Z815,(R Z4176 u56 56),Z815,Z815⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5373 u36 36),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2434,(R (R Z6690 u52 52) u116 116),Z2434,Z2434⟩⟩,⟨⟨Z393,Z3443,(R Z7458 u99 99),Z393⟩,⟨(R u91 Z977 91),Z4452,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u94 Z1643 94),(R Z5848 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u37 Z2703 37),(R Z6840 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z587 u44 44),Z3644,(R Z7743 u104 104),(R Z587 u44 44)⟩,⟨(R u94 Z1141 94),(R Z4712 u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1971 37),Z6170,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2907 u116 116),(R (R Z6997 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z3861,(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4950,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2265 108),Z6396,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3105,(R (R (R Z7141 u52 52) u99 99) u116 116),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z184,Z3305,Z7338,Z184⟩,⟨(R Z852 u21 21),Z4248,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1539 94),(R Z5454 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u110 (R u108 Z2473 108) 110),(R Z6723 u104 104),(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩⟩,⟨⟨(R u65 Z450 65),Z3495,(R (R Z7508 u52 52) u116 116),(R u65 Z450 65)⟩,⟨(R Z1015 u52 52),Z4524,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5999 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2760,(R (R Z6874 u52 52) u116 116),Z2760,Z2760⟩⟩,⟨⟨Z608,Z3713,(R (R Z7773 u99 99) u104 104),Z608⟩,⟨Z1182,(R Z4775 u8 8),Z1182,Z1182⟩,⟨(R u57 Z2076 57),Z6232,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z744,(R Z3976 u8 8),Z744,Z744⟩,⟨(R u27 Z1364 27),(R (R Z5017 u36 36) u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2299 u46 46),(R Z6537 u104 104),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3160,Z7178,Z3160,Z3160⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40987 ok40987)
