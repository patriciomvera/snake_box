import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s22166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150611967044938924060) (lf 57349) (lf 57349)) (node (lf 128105521225897) (lf 1062977062656868403) (lf 128105521225897) (lf 128105521225897)) (node (lf 12839492372788973043740) (lf 882790194729222170) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178765)) (node (node (lf 1206988890263601156) (lf 8265006138411358617658) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417827) (lf 882780301137838088) (lf 417827) (lf 417827)) (node (lf 130307497435301) (lf 107763145932836) (lf 130307497435301) (lf 130307497435301)) (lf 3211615)) (node (node (lf 33537051025421) (lf 1112492471449255948) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 103363488743436) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449747505) (lf 901200) (lf 7449747505) (lf 7449747505)) (lf 102265856147496)) (node (node (lf 1008911880453062808) (lf 90167940333604) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545776) (lf 11811553294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2072701) (lf 129749620605008) (lf 2072701) (lf 2072701)) (lf 136354877866086))) (node (node (node (lf 872488965) (lf 9298113863140357341214) (lf 872488965) (lf 872488965)) (node (lf 33538124849165) (lf 1062924286097997832) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332690051153) (lf 1062934181837635610) (lf 53332690051153) (lf 53332690051153)) (lf 3375389)) (node (node (lf 1728659) (lf 9371954901322555981888) (lf 1728659) (lf 1728659)) (node (lf 1515699) (lf 9445777875628221857800) (lf 1515699) (lf 1515699)) (node (lf 7047274537) (lf 8707709969688055742500) (lf 7047274537) (lf 7047274537)) (lf 3449251)) (node (node (lf 121508719730843) (lf 2023438) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 8117414146134136815628) (lf 106115557138605) (lf 106115557138605)) (node (lf 2007267) (lf 8117450194722365145136) (lf 2007267) (lf 2007267)) (lf 123156845821996)) (node (node (lf 99517413531813) (lf 15570108467) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909065) (lf 990895278289027086) (lf 15503909065) (lf 15503909065)) (node (lf 9445872513900345131196) (lf 1062970465721352284) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 9371657643955939688476))) (node (node (node (lf 1105927) (lf 8486529186987256873000) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 9445453616455050592264) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510223393) (lf 10738319392) (lf 6510223393) (lf 6510223393)) (lf 3359031)) (node (node (lf 2080563219) (lf 9150593984532266614870) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 5903651734897633214476) (lf 4362543145) (lf 4362543145)) (node (lf 7449976939) (lf 90167336222756) (lf 7449976939) (lf 7449976939)) (lf 10469531676)) (node (node (lf 52228882915351) (lf 990876586591281178) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341871) (lf 990868891218182156) (lf 8523341871) (lf 8523341871)) (node (lf 8389566517) (lf 96764405989424) (lf 8389566517) (lf 8389566517)) (lf 105565599039546)) (node (node (lf 6912598055) (lf 1044931878560006192) (lf 6912598055) (lf 6912598055)) (node (lf 51132995625029) (lf 1153049056546455566) (lf 51132995625029) (lf 51132995625029)) (lf 70927023841377) (lf 8412490002516081475612))) (node (node (node (lf 110511187370119) (lf 9150539918246993887276) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477615) (lf 127552476479496) (lf 4362477615) (lf 4362477615)) (node (lf 59930430971973) (lf 882793495277371424) (lf 59930430971973) (lf 59930430971973)) (lf 3342661)) (node (node (lf 101715631349897) (lf 12013600776) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532957909018) (lf 6936696424625011425292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138554371768492) (lf 12617236540) (lf 138554371768492) (lf 138554371768492)) (lf 126454307012636)) (node (node (lf 53328528777241) (lf 87968917078048) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268019740704) (lf 990876586591076366) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2089207) (lf 107759522152516) (lf 2089207) (lf 2089207)) (lf 16913072252)) (node (node (lf 57727112224777) (lf 1062952874139287612) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510256153) (lf 107762474844186) (lf 6510256153) (lf 6510256153)) (lf 141304224555201) (lf 9297996768450533867548)))) (node (node (node (node (lf 286727) (lf 9298194926834138529820) (lf 286727) (lf 286727)) (node (lf 8560118009301034123428) (lf 135805256188008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 138553499295956) (lf 990876586591518746) (lf 138553499295956) (lf 138553499295956)) (lf 3293453)) (node (node (lf 10470137988) (lf 8486457139288823463994) (lf 10470137988) (lf 10470137988)) (node (lf 1466531) (lf 1062924286098538504) (lf 1466531) (lf 1466531)) (node (lf 9003056068993060733092) (lf 127554355527716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408231)) (node (node (lf 51129505521677) (lf 1112510063635562508) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977629) (lf 9396011020) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657936465) (lf 129757136912476) (lf 8657936465) (lf 8657936465)) (lf 125355600674856)) (node (node (lf 1017911383462019235) (lf 12617932860) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602263833815416992) (lf 14764703758) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 114852675792889672658419804) (lf 127550731649104) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 139654889193596))) (node (node (node (lf 4630618117) (lf 7822203205952626606120) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 6936669400828223897608) (lf 103915728511141) (lf 103915728511141)) (node (lf 8657838175) (lf 738678305187987488) (lf 8657838175) (lf 8657838175)) (lf 3277089)) (node (node (lf 12147990675) (lf 1117018065336205412) (lf 12147990675) (lf 12147990675)) (node (lf 2023609) (lf 720652908340822028) (lf 2023609) (lf 2023609)) (node (lf 66527500738601) (lf 882795694300626980) (lf 66527500738601) (lf 66527500738601)) (lf 3375485)) (node (node (lf 103914654638221) (lf 135805256138766) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971869) (lf 8117450174931155845132) (lf 139100905971869) (lf 139100905971869)) (node (lf 2023651) (lf 882802291370393648) (lf 2023651) (lf 2023651)) (lf 138550008840236)) (node (node (lf 125905692565637) (lf 15838576691) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 107757508788238) (lf 13490495625) (lf 13490495625)) (node (lf 9445872510601273245884) (lf 1153049056546455646) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 8412471988117571960860))) (node (node (node (lf 10134560903) (lf 9371981909726180720680) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 738665111048454152) (lf 61026184060943) (lf 61026184060943)) (node (lf 17181712604) (lf 8117360113933724549152) (lf 17181712604) (lf 17181712604)) (lf 3391803)) (node (node (lf 14429642899) (lf 9150621013826612281444) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 6936669403027247153164) (lf 12953526453) (lf 12953526453)) (node (lf 8389501035) (lf 103365904662576) (lf 8389501035) (lf 8389501035)) (lf 139651399532611)) (node (node (lf 88521357615255) (lf 1062934181702950938) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 76973196689420) (lf 17114341567) (lf 17114341567)) (node (lf 16712114389) (lf 8117450201319434911804) (lf 16712114389) (lf 16712114389)) (lf 136351925076026)) (node (node (lf 15503532199) (lf 1112518862144634928) (lf 15503532199) (lf 15503532199)) (node (lf 14832804037) (lf 87971265249306) (lf 14832804037) (lf 14832804037)) (lf 8658083905) (lf 9371720694350722990108))) (node (node (node (lf 756688309476966532) (lf 9371909854331165917228) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524526761) (lf 7231916385199915925512) (lf 97318524526761) (lf 97318524526761)) (node (lf 107598678076773038304280612) (lf 990879885260718112) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833)) (node (node (lf 32437673631771) (lf 990890333439754248) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 8560009903114404757516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7449927727) (lf 140750105870396) (lf 7449927727) (lf 7449927727)) (lf 92369580261406)) (node (node (lf 10625756967207516209176) (lf 11006828580) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 10737680398) (lf 106115691323553) (lf 106115691323553)) (node (lf 113643749955258445950943288) (lf 1044942872669569092) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 126458065109076)) (node (node (lf 97318121824421) (lf 107764152778820) (lf 97318121824421) (lf 97318121824421)) (node (lf 6376104027) (lf 129752707727386) (lf 6376104027) (lf 6376104027)) (lf 1157564759124213952) (lf 1135017067730141212)))) (node (node (node (node (lf 1106053) (lf 7822176178857304195102) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034107016) (lf 76974940848136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 138553297895580) (lf 84669777969178) (lf 138553297895580) (lf 138553297895580)) (lf 3244303)) (node (node (lf 9961448981879698046982) (lf 8486529196882861523002) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685090997) (lf 8707854069482969071624) (lf 12685090997) (lf 12685090997)) (node (lf 15638257891) (lf 6936768495413189017636) (lf 15638257891) (lf 15638257891)) (lf 3309933)) (node (node (lf 10805813403) (lf 1062926485121556492) (lf 10805813403) (lf 10805813403)) (node (lf 68723570810925) (lf 140746884644876) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657903665) (lf 901214) (lf 8657903665) (lf 8657903665)) (lf 139649252048936)) (node (node (lf 55528357437477) (lf 655411) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459212463387459588) (lf 901134) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139105067049149) (lf 140746079191120) (lf 139105067049149) (lf 139105067049149)) (lf 9150539907251877609496))) (node (node (node (lf 11074084997) (lf 1008916278968844328) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 8707556831907562078216) (lf 130304812916909) (lf 130304812916909)) (node (lf 70925010329633) (lf 9445471644047699640352) (lf 70925010329633) (lf 70925010329633)) (lf 3375401)) (node (node (lf 14295670941) (lf 8412724220483030745172) (lf 14295670941) (lf 14295670941)) (node (lf 1564839) (lf 846753699786244108) (lf 1564839) (lf 1564839)) (node (lf 136904835899593) (lf 1062939679261327396) (lf 136904835899593) (lf 136904835899593)) (lf 3473789)) (node (node (lf 14832345229) (lf 10335182874) (lf 14832345229) (lf 14832345229)) (node (lf 9298010295745849426076) (lf 9445615748240659480588) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2056371) (lf 1062946276331094064) (lf 2056371) (lf 2056371)) (lf 13423198254)) (node (node (lf 8412490009117514285188) (lf 901171) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876635) (lf 140746078945294) (lf 876635) (lf 876635)) (node (lf 115457138711704186634616894) (lf 1153049056546504808) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9371702679952213475356))) (node (node (node (lf 1368199) (lf 7084387488397454164012) (lf 1368199) (lf 1368199)) (node (lf 12752126127) (lf 738665113061720072) (lf 12752126127) (lf 12752126127)) (node (lf 140752589652128) (lf 792721502729797664) (lf 140752589652128) (lf 140752589652128)) (lf 3375425)) (node (node (lf 2214797321) (lf 9372081023002843512934) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 693631314737446924) (lf 12953526441) (lf 12953526441)) (node (lf 8389500973) (lf 11811930160) (lf 8389500973) (lf 8389500973)) (lf 94568469331996)) (node (node (lf 855771900802187414) (lf 12013797408) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819226783) (lf 9445777877827245113356) (lf 12819226783) (lf 12819226783)) (node (lf 16980549813) (lf 8707854098070271393852) (lf 16980549813) (lf 16980549813)) (lf 123158187999296)) (node (node (lf 15503581351) (lf 1112496872717058108) (lf 15503581351) (lf 15503581351)) (node (lf 135254360342678) (lf 8707583863400931000346) (lf 135254360342678) (lf 135254360342678)) (lf 8658067521) (lf 8412499009715336232988))) (node (node (node (lf 900812294652502150) (lf 9297996778346138517550) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 864788446912544936) (lf 8707655911099364409352) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130307497681061) (lf 87968312967200) (lf 130307497681061) (lf 130307497681061)) (lf 3342673)) (node (node (lf 837756402579759250) (lf 98415686041612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548349) (lf 7231862344203410636812) (lf 1548349) (lf 1548349)) (node (lf 8657952877) (lf 127556503011396) (lf 8657952877) (lf 8657952877)) (lf 116558836432926)) (node (node (lf 106113677893785) (lf 90167940087844) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557105825) (lf 1044923081459761166) (lf 106115557105825) (lf 106115557105825)) (node (lf 1121531563521933496) (lf 9445777908613570691140) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 136353804124246)) (node (node (lf 128104447402121) (lf 135805256138832) (lf 128104447402121) (lf 128104447402121)) (node (lf 53332555817045) (lf 792718203121172506) (lf 53332555817045) (lf 53332555817045)) (lf 3195139) (lf 8265105201110486532124)))) (node (node (node (node (lf 1335431) (lf 9297942726354516951070) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 693629111150690312) (lf 59926672416805) (lf 59926672416805)) (node (lf 69825364418591) (lf 990876587799576602) (lf 69825364418591) (lf 69825364418591)) (lf 3391763)) (node (node (lf 1204243) (lf 1008916280579457088) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 74774173433864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7047274597) (lf 792723700679311396) (lf 7047274597) (lf 7047274597)) (lf 3252619)) (node (node (lf 12684861595) (lf 135799082172428) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187765) (lf 792710506539778060) (lf 106115557187765) (lf 106115557187765)) (node (lf 958515) (lf 15838593132) (lf 958515) (lf 958515)) (lf 105564659515436)) (node (node (lf 88255274414894044026257412) (lf 14765416540) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125357748953220) (lf 96763331870734) (lf 125357748953220) (lf 125357748953220)) (node (lf 139104664527069) (lf 1153042459476607068) (lf 139104664527069) (lf 139104664527069)) (lf 900806797361922076))) (node (node (node (lf 13221601413) (lf 8486457129393218813992) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 8117288043145546956808) (lf 130303739076749) (lf 130303739076749)) (node (lf 70925010313297) (lf 10738073632) (lf 70925010313297) (lf 70925010313297)) (lf 3359023)) (node (node (lf 954862087250788484) (lf 9298194957620464107604) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023591) (lf 1044912086343335948) (lf 2023591) (lf 2023591)) (node (lf 1117020816129425576) (lf 8707854084876131860516) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408255)) (node (node (lf 18144022454287) (lf 846775146571595802) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341807) (lf 1152998479011381260) (lf 4228341807) (lf 4228341807)) (node (lf 8389599349) (lf 8707854091473201627184) (lf 8389599349) (lf 8389599349)) (lf 105565196386356)) (node (node (lf 1368103) (lf 1112496871911751728) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 127550328913934) (lf 14430150867) (lf 14430150867)) (lf 140204511772862) (lf 7084324429206577840156))) (node (node (node (lf 1188972292462395396) (lf 1026930677746794540) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941189365801) (lf 107761266884616) (lf 26941189365801) (lf 26941189365801)) (node (lf 15369789603) (lf 846764698258341920) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 88520954929289) (lf 1112466082901360648) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 9445426597056309575692) (lf 16711622825) (lf 16711622825)) (node (lf 16913375460) (lf 140749300564016) (lf 16913375460) (lf 16913375460)) (lf 116558702215196)) (node (node (lf 1318945) (lf 1044923081459916832) (lf 1318945) (lf 1318945)) (node (lf 35738222010401) (lf 738675003700232206) (lf 35738222010401) (lf 35738222010401)) (node (lf 991351) (lf 990899676335702084) (lf 991351) (lf 991351)) (lf 15034024032)) (node (node (lf 22542605918217) (lf 1044938475629772860) (lf 22542605918217) (lf 22542605918217)) (node (lf 8120967255) (lf 8707601877799440515098) (lf 8120967255) (lf 8120967255)) (lf 141304358969537) (lf 7822257242551085383708))) (node (node (node (lf 221195) (lf 8264979113515059462196) (lf 221195) (lf 221195)) (node (lf 105564995944616) (lf 8707709954294892953608) (lf 105564995944616) (lf 105564995944616)) (node (lf 134705812644037) (lf 1062937480372518944) (lf 134705812644037) (lf 134705812644037)) (lf 3244381)) (node (node (lf 1286173) (lf 1112479277309526028) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 8560027917512914272268) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944145) (lf 14764703824) (lf 7449944145) (lf 7449944145)) (lf 136350046027806)) (node (node (lf 1008894837821505688) (lf 1062947929356861476) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695665) (lf 90165322481678) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523833403) (lf 1062970465587003472) (lf 8523833403) (lf 8523833403)) (lf 138553498501216)) (node (node (lf 101716168319113) (lf 120958292312156) (lf 101716168319113) (lf 101716168319113)) (node (lf 68725718556701) (lf 8117414153830718210074) (lf 68725718556701) (lf 68725718556701)) (lf 3178761) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 155653) (lf 9298185919634883772444) (lf 155653) (lf 155653)) (node (lf 128104984289417) (lf 1062977063395098728) (lf 128104984289417) (lf 128104984289417)) (node (lf 12839492374438441811996) (lf 8117450182627737239578) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3195149)) (node (node (lf 1206988891270258698) (lf 954873084648259642) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 417811) (lf 990866690986868744) (lf 417811) (lf 417811)) (node (lf 9003074085041039229124) (lf 11006509092) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163)) (node (node (lf 51129237069837) (lf 882803942651101196) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 107761535320076) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657936489) (lf 17180917840) (lf 8657936489) (lf 8657936489)) (lf 105564391079976)) (node (node (lf 11208532131) (lf 11811577904) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 12616957966) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926889492573) (lf 7382745168) (lf 70926889492573) (lf 70926889492573)) (lf 138553901154406))) (node (node (node (lf 2483101701) (lf 9298194927933650157598) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 74774172778504) (lf 59927477723173) (lf 59927477723173)) (node (lf 70925010329693) (lf 9445795899922336022554) (lf 70925010329693) (lf 70925010329693)) (lf 3522845)) (node (node (lf 10403111059) (lf 9298276011418640646208) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 1062924286232985608) (lf 1564857) (lf 1564857)) (node (lf 66527500754985) (lf 882795692287361060) (lf 66527500754985) (lf 66527500754985)) (lf 3473785)) (node (node (lf 10805813389) (lf 103366105989134) (lf 10805813389) (lf 10805813389)) (node (lf 106115557138589) (lf 8560136003903971360780) (lf 106115557138589) (lf 106115557138589)) (node (lf 2007251) (lf 882802290296651824) (lf 2007251) (lf 2007251)) (lf 125355869110316)) (node (node (lf 125905692598437) (lf 15570722920) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794311) (lf 1044938474622779406) (lf 15503794311) (lf 15503794311)) (node (lf 9445872513900345000124) (lf 1153042459476738140) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6346436651858344083484))) (node (node (node (lf 1006706695) (lf 9150611973642008690728) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 90169080578056) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8657838113) (lf 140748226822176) (lf 8657838113) (lf 8657838113)) (lf 3408183)) (node (node (lf 10671562903) (lf 9372081014206750490710) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 6051225687487578062860) (lf 8120705081) (lf 8120705081)) (node (lf 8255283307) (lf 1062939679395774500) (lf 8255283307) (lf 8255283307)) (lf 10603749406)) (node (node (lf 52228882915343) (lf 990890334647713818) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575611) (lf 9445723834631716569100) (lf 12953575611) (lf 12953575611)) (node (lf 7852564565) (lf 8707908134668730171440) (lf 7852564565) (lf 7852564565)) (lf 13423296570)) (node (node (lf 11342766243) (lf 1112516663121346608) (lf 11342766243) (lf 11342766243)) (node (lf 6241820741) (lf 129749754937358) (lf 6241820741) (lf 6241820741)) (lf 70927023841345) (lf 8486276978811053899804))) (node (node (node (lf 92919001325701) (lf 9298113870836938735660) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288703017) (lf 129751499767816) (lf 3288703017) (lf 3288703017)) (node (lf 57731139018789) (lf 1044923081460154400) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)) (node (node (lf 828750302635278472) (lf 806241099449761800) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105016045559963) (lf 7231844329804901122060) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523735147) (lf 127555966140476) (lf 8523735147) (lf 8523735147)) (lf 136349911810076)) (node (node (lf 10625756950164884652056) (lf 135800424349728) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228420168508112928) (lf 1044919782924828686) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 2023655) (lf 1153029265336959044) (lf 2023655) (lf 2023655)) (lf 17047289982)) (node (node (lf 57727649128457) (lf 1112518862949941308) (lf 57727649128457) (lf 57727649128457)) (node (lf 8120868889) (lf 10335420442) (lf 8120868889) (lf 8120868889)) (lf 141303956119745) (lf 9371783744745506291740)))) (node (node (node (node (lf 548871) (lf 9298275991627431346204) (lf 548871) (lf 548871)) (node (lf 8560081976655523119240) (lf 1153057309863182440) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 123160135106716) (lf 84668704227354) (lf 123160135106716) (lf 123160135106716)) (lf 3326221)) (node (node (lf 11543879812) (lf 9150539925943575281722) (lf 11543879812) (lf 11543879812)) (node (lf 1466515) (lf 74774173319176) (lf 1466515) (lf 1466515)) (node (lf 9003074083391570215076) (lf 129753378816036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615)) (node (node (lf 51131384602653) (lf 98415686696972) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311925) (lf 127552744914956) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657936433) (lf 14764851292) (lf 8657936433) (lf 8657936433)) (lf 126455112319016)) (node (node (lf 1351717) (lf 16577429564) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 770062) (lf 565315) (lf 565315)) (node (lf 114852675792889672658419772) (lf 1153049056546455632) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 8265006119719660945432))) (node (node (node (lf 4630814725) (lf 9297942731852075089960) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 693629114774667272) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510338081) (lf 8117306070738196004896) (lf 6510338081) (lf 6510338081)) (lf 3326241)) (node (node (lf 12147990681) (lf 1117019164847833190) (lf 12147990681) (lf 12147990681)) (node (lf 1564851) (lf 738667307118739468) (lf 1564851) (lf 1564851)) (node (lf 8121032745) (lf 990882084149657636) (lf 8121032745) (lf 8121032745)) (lf 3391869)) (node (node (lf 121506840682637) (lf 129754385448974) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 8560172032700990390284) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2023635) (lf 990888681219424304) (lf 2023635) (lf 2023635)) (lf 139649520484396)) (node (node (lf 125906229436549) (lf 15839158380) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012041) (lf 1044942872669356046) (lf 15638012041) (lf 15638012041)) (node (lf 2089087) (lf 129749754937438) (lf 2089087) (lf 2089087)) (lf 8486258964412544385052))) (node (node (node (lf 11208302727) (lf 9372080988917983051816) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 8117306057544056471560) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101296800) (lf 792721501656055840) (lf 15101296800) (lf 15101296800)) (lf 3522875)) (node (node (lf 10671546503) (lf 9298194966416557129828) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 7231817308207136849932) (lf 12416622761) (lf 12416622761)) (node (lf 7315742765) (lf 107763951239216) (lf 7315742765) (lf 7315742765)) (lf 136349643374616)) (node (node (lf 105014166282395) (lf 1062947928685772826) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 1152998479011495948) (lf 12819325103) (lf 12819325103)) (node (lf 16712114357) (lf 8560172059089269456956) (lf 16712114357) (lf 16712114357)) (lf 138550948364346)) (node (node (lf 11745419427) (lf 98418102747184) (lf 11745419427) (lf 11745419427)) (node (lf 16443482325) (lf 6936696432321592819738) (lf 16443482325) (lf 16443482325)) (lf 8658067577) (lf 6862972507520915324956))) (node (node (node (lf 900803497552822404) (lf 9298167914032467279916) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783085) (lf 792708306576998408) (lf 106114751783085) (lf 106114751783085)) (node (lf 128108474425541) (lf 8560280130087163756576) (lf 128108474425541) (lf 128108474425541)) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 74774173081608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004373065261234) (lf 8707583855704349605900) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8523735087) (lf 13153992772) (lf 8523735087) (lf 8523735087)) (lf 95668115193886)) (node (node (lf 106113677910169) (lf 792723697793630244) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 792721498568917006) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153058410315284712) (lf 107759522267204) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 138552693194836)) (node (node (lf 92919941079177) (lf 107764152909892) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241869851) (lf 10335666202) (lf 6241869851) (lf 6241869851)) (lf 1157564758855778496) (lf 8412670146501176623132)))) (node (node (node (node (lf 1204357) (lf 7895981169550786134046) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 630578719991365640) (lf 1417261) (lf 1417261)) (node (lf 69825498701911) (lf 990876586725834778) (lf 69825498701911) (lf 69825498701911)) (lf 3260687)) (node (node (lf 1215988393071165446) (lf 9298194943326812946490) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12416622757) (lf 990866692194926600) (lf 12416622757) (lf 12416622757)) (node (lf 15638257831) (lf 7231916400593078714404) (lf 15638257831) (lf 15638257831)) (lf 3285391)) (node (node (lf 103914654638235) (lf 1062926485860220940) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570745373) (lf 7231916387398939181068) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047094321) (lf 129757942218856) (lf 7047094321) (lf 7047094321)) (lf 95669054717996)) (node (node (lf 55528894308389) (lf 1466448) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221259480481796) (lf 17180917774) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 141304224653533) (lf 1044956066809102428) (lf 141304224653533) (lf 141304224653533)) (lf 8265105198911463276568))) (node (node (node (lf 13221568645) (lf 1026930677478359080) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 87970057289736) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510321745) (lf 96767761055776) (lf 6510321745) (lf 6510321745)) (lf 3408169)) (node (node (lf 810733705035399300) (lf 9150593983432754987092) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564823) (lf 882782497342078988) (lf 1564823) (lf 1564823)) (node (lf 136904835899561) (lf 90167336108068) (lf 136904835899561) (lf 136904835899561)) (lf 3539325)) (node (node (lf 14832607389) (lf 12013748250) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 990868890010124300) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1859795) (lf 96764405874736) (lf 1859795) (lf 1859795)) (lf 123156980039726)) (node (node (lf 8412526037914533249156) (lf 1466478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1486246157188874250) (lf 1044956066809085966) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 140754603163894) (lf 6420241642551826022428))) (node (node (node (lf 1122313) (lf 7822257251347178405932) (lf 1122313) (lf 1122313)) (node (lf 104465417232550) (lf 9445471630853560107016) (lf 104465417232550) (lf 104465417232550)) (node (lf 6913040483) (lf 8117414157129253093408) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 3825410057) (lf 9372081032898448162936) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 8559982881516640485388) (lf 12953526425) (lf 12953526425)) (node (lf 68726792429613) (lf 127555160834096) (lf 68726792429613) (lf 68726792429613)) (lf 95667980976156)) (node (node (lf 104464343359642) (lf 87966299349024) (lf 104464343359642) (lf 104464343359642)) (node (lf 17114325151) (lf 1062926485256241164) (lf 17114325151) (lf 17114325151)) (node (lf 16443547861) (lf 990895279497248828) (lf 16443547861) (lf 16443547861)) (lf 136352327729216)) (node (node (lf 15503515783) (lf 990895284127760444) (lf 15503515783) (lf 15503515783)) (node (lf 6510272597) (lf 90170288537626) (lf 6510272597) (lf 6510272597)) (lf 8658034785) (lf 9150368772665060474908))) (node (node (node (lf 900812294652502148) (lf 9150539919346505515054) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318457409704) (lf 792708308590264328) (lf 97318457409704) (lf 97318457409704)) (node (lf 125909316706469) (lf 8707908125872637149216) (lf 125909316706469) (lf 125909316706469)) (lf 3211609)) (node (node (lf 86871888846994) (lf 806229005090111500) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738222026805) (lf 738667310071709708) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449976913) (lf 129755526299716) (lf 7449976913) (lf 7449976913)) (lf 117658348077086)) (node (node (lf 123708011454621) (lf 990882085961695268) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 1062937480237678606) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153058410315186360) (lf 1153029265337204804) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 139652339056726)) (node (node (lf 101716705222821) (lf 140746078945331) (lf 101716705222821) (lf 101716705222821)) (node (lf 68725987057749) (lf 8560081968405024210970) (lf 68725987057749) (lf 68725987057749)) (lf 3252619) (lf 9150548916650155622428)))) (node (node (node (node (lf 1335443) (lf 8265006123018195828766) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 720650709317566472) (lf 33538393350157) (lf 33538393350157)) (node (lf 12913288357932669026334) (lf 1044919782925385754) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3162395)) (node (node (lf 10109185075051814371347) (lf 8412724209487914467392) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 466995) (lf 1152996279988240392) (lf 466995) (lf 466995)) (node (lf 66527500755045) (lf 8707655926492527198244) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 14832345243) (lf 98416625664014) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472891) (lf 8560081960708442816524) (lf 139101174472891) (lf 139101174472891)) (node (lf 1007667) (lf 140753327095916) (lf 1007667) (lf 1007667)) (lf 13423181868)) (node (node (lf 99517145063587) (lf 16577691740) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276696404100) (lf 1044931877552914446) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104664527037) (lf 8707908158857985982556) (lf 139104664527037) (lf 139104664527037)) (lf 7895918118056491204636))) (node (node (node (lf 1351813) (lf 9298113868637915480104) (lf 1351813) (lf 1351813)) (node (lf 130304812884109) (lf 8560009900915381501960) (lf 130304812884109) (lf 130304812884109)) (node (lf 53332555735073) (lf 120957017227296) (lf 53332555735073) (lf 53332555735073)) (lf 3440943)) (node (node (lf 954862087519223940) (lf 9298276022413756923988) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2023575) (lf 1062926485121253388) (lf 2023575) (lf 2023575)) (node (lf 1049465172316979368) (lf 990882085357715492) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441023)) (node (node (lf 52229017165851) (lf 1112492472388780058) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341791) (lf 990868890144440332) (lf 4228341791) (lf 4228341791)) (node (lf 8121131093) (lf 990888682427482160) (lf 8121131093) (lf 8121131093)) (lf 13423247412)) (node (node (lf 2751782947) (lf 990890336124108848) (lf 2751782947) (lf 2751782947)) (node (lf 14430134419) (lf 7382745102) (lf 14430134419) (lf 14430134419)) (lf 2105473) (lf 900814493943431196))) (node (node (node (lf 1188972293469052934) (lf 1117002670294368300) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288719405) (lf 9127460872) (lf 3288719405) (lf 3288719405)) (node (lf 15504007331) (lf 882793493264105504) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 10805780617) (lf 98415417606152) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 6051252709085342334988) (lf 16711622809) (lf 16711622809)) (node (lf 138554371768492) (lf 107764756545596) (lf 138554371768492) (lf 138554371768492)) (lf 117658213859356)) (node (node (lf 18144022470681) (lf 1044923082466983968) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 10334978062) (lf 35738221944865) (lf 35738221944865)) (node (lf 1040503) (lf 107758448410692) (lf 1040503) (lf 1040503)) (lf 15302459492)) (node (node (lf 26940786647049) (lf 1112516663926652988) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510272537) (lf 738675008666370074) (lf 6510272537) (lf 6510272537)) (lf 141304358772929) (lf 8264979100320919928860))) (node (node (node (lf 1155085) (lf 8265006135112823734324) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 846751504118808584) (lf 1466419) (lf 1466419)) (node (lf 128108474179749) (lf 1153009474127904800) (lf 128108474179749) (lf 128108474179749)) (lf 3277149)) (node (node (lf 18143888236557) (lf 12013633548) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504365) (lf 8707601870102859120652) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449944113) (lf 770128) (lf 7449944113) (lf 7449944113)) (lf 138549069316126)) (node (node (lf 8265006124671624773784) (lf 1062939679999754276) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 1062939679260966926) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114833147) (lf 120953661784144) (lf 17114833147) (lf 17114833147)) (lf 139653010145376)) (node (node (lf 128105521160357) (lf 135804450750556) (lf 128105521160357) (lf 128105521160357)) (node (lf 12839492374438441861204) (lf 8560136011600552755226) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3211529) (lf 9298167905236374257692))))) (node (node (node (node (node (lf 548869) (lf 9371972895929856196636) (lf 548869) (lf 548869)) (node (lf 128105521160329) (lf 1112518865902731368) (lf 128105521160329) (lf 128105521160329)) (node (lf 139103322218709) (lf 8560172040397571784730) (lf 139103322218709) (lf 139103322218709)) (lf 3244301)) (node (node (lf 9887652997285959254020) (lf 1135017069743407162) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482931) (lf 74773099577352) (lf 1482931) (lf 1482931)) (node (lf 9003074085041039229092) (lf 120957285662756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342687)) (node (node (lf 51131384569883) (lf 1112496869495832588) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 9395896332) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726417) (lf 14764720220) (lf 7315726417) (lf 7315726417)) (lf 13423149096)) (node (node (lf 15235063971) (lf 12013928496) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 13153894414) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70926889361469) (lf 140746079060048) (lf 70926889361469) (lf 70926889361469)) (lf 138555109113976))) (node (node (node (lf 4630585349) (lf 9372080983420424912926) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 6051225685288554807304) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332690051105) (lf 90170691190816) (lf 53332690051105) (lf 53332690051105)) (lf 3178785)) (node (node (lf 14161240211) (lf 9372062987713613070400) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 9445795890026731372552) (lf 1515687) (lf 1515687)) (node (lf 8121032805) (lf 8117450188125295378468) (lf 8121032805) (lf 8121032805)) (lf 3187075)) (node (node (lf 12684894365) (lf 135802302988302) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472885) (lf 846753703142064140) (lf 139101174472885) (lf 139101174472885)) (node (lf 2007219) (lf 8560172052492199690288) (lf 2007219) (lf 2007219)) (lf 126455380754476)) (node (node (lf 125906229469349) (lf 15570231400) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200129670) (lf 1062952873400696846) (lf 126458200129670) (lf 126458200129670)) (node (lf 9445872513899808129212) (lf 1062977062656868446) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 6862945485923151052828))) (node (node (node (lf 1543626759) (lf 9150620980841263448104) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 6493992579054663139336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 70925010214945) (lf 7231916398394055458848) (lf 70925010214945) (lf 70925010214945)) (lf 3424567)) (node (node (lf 14429659287) (lf 9298185957018279116896) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 84671790792716) (lf 3825541145) (lf 3825541145)) (node (lf 1941613) (lf 9445795905419894161444) (lf 1941613) (lf 1941613)) (lf 1638467)) (node (node (lf 52228882882575) (lf 1112510064575086618) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575599) (lf 1044912086343991308) (lf 12953575599) (lf 12953575599)) (node (lf 16980582645) (lf 1044931877956026416) (lf 16980582645) (lf 16980582645)) (lf 116560715481146)) (node (node (lf 11745435815) (lf 1062946276330856496) (lf 11745435815) (lf 11745435815)) (node (lf 14832804051) (lf 140746079191054) (lf 14832804051) (lf 14832804051)) (lf 8658083961) (lf 9150359765465805717532))) (node (node (node (lf 110511187370117) (lf 9371900847131911159852) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477609) (lf 9127706632) (lf 4362477609) (lf 4362477609)) (node (lf 59930162274341) (lf 1062937480238071840) (lf 59930162274341) (lf 59930162274341)) (lf 3195211)) (node (node (lf 1269787) (lf 98415418146824) (lf 1269787) (lf 1269787)) (node (lf 138001528627387) (lf 720652911562194956) (lf 138001528627387) (lf 138001528627387)) (node (lf 7449960495) (lf 129754989428796) (lf 7449960495) (lf 7449960495)) (lf 138548935098396)) (node (node (lf 10625756967207516225564) (lf 11006271524) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421873) (lf 1062934181702746126) (lf 106115691421873) (lf 106115691421873)) (node (lf 2023639) (lf 8560280149878373056580) (lf 2023639) (lf 2023639)) (lf 123159530176596)) (node (node (lf 89464347826477860678582308) (lf 135802303397948) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8120967193) (lf 120956614574106) (lf 8120967193) (lf 8120967193)) (lf 1157564759124410592) (lf 1008916278163537948)))) (node (node (node (node (lf 548883) (lf 9372062967922403770396) (lf 548883) (lf 548883)) (node (lf 8560118005452542083208) (lf 135805524623468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1135030266232471708) (lf 1044919782925271066) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3162383)) (node (node (lf 11544002701) (lf 9298113878533520130106) (lf 11544002701) (lf 11544002701)) (node (lf 93091568025198314593337380) (lf 1152996279988125704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003074085041038983332) (lf 11006754852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195245)) (node (node (lf 51131384569869) (lf 135799082041356) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 129751768203276) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315529777) (lf 15570108510) (lf 7315529777) (lf 7315529777)) (lf 136350717116456)) (node (node (lf 55528088969251) (lf 13154803780) (lf 55528088969251) (lf 55528088969251)) (node (lf 1613893) (lf 15570108430) (lf 1613893) (lf 1613893)) (node (lf 114852675792889672658288700) (lf 129749754937424) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7896161310237346398232))) (node (node (node (lf 9463472261) (lf 7822257249148155150376) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 8117261021547782684680) (lf 130304007577765) (lf 130304007577765)) (node (lf 70925010329681) (lf 8707601881097975398432) (lf 70925010329681) (lf 70925010329681)) (lf 3195173)) (node (node (lf 12147957893) (lf 8265105231896812109908) (lf 12147957893) (lf 12147957893)) (node (lf 1466535) (lf 9395355660) (lf 1466535) (lf 1466535)) (node (lf 128108608659625) (lf 90166262366244) (lf 128108608659625) (lf 128108608659625)) (lf 3416479)) (node (node (lf 121508719763613) (lf 135805524606990) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697964) (lf 8707745985290935238668) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2056419) (lf 96763332132912) (lf 2056419) (lf 2056419)) (lf 102266258800686)) (node (node (lf 6641602578041397330052) (lf 15838666860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 107759522054158) (lf 128106595131529) (lf 128106595131529)) (node (lf 70927023726687) (lf 140746079191134) (lf 70927023726687) (lf 70927023726687)) (lf 9150341751067296202780))) (node (node (node (lf 1122439) (lf 6862999537914772619308) (lf 1122439) (lf 1122439)) (node (lf 11142328850567662002214) (lf 738665111987978248) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 140752589652128) (lf 8560081971703559094304) (lf 140752589652128) (lf 140752589652128)) (lf 3309885)) (node (node (lf 1253401) (lf 9371981942711529554020) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 693631313797922828) (lf 12416622745) (lf 12416622745)) (node (lf 8389501029) (lf 11811815472) (lf 8389501029) (lf 8389501029)) (lf 86871887822876)) (node (node (lf 855771900802187414) (lf 1062934182441615386) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325087) (lf 8707908114877520871436) (lf 12819325087) (lf 12819325087)) (node (lf 16980549861) (lf 882808888440160316) (lf 16980549861) (lf 16980549861)) (lf 139650460008506)) (node (node (lf 15503515811) (lf 135801498091568) (lf 15503515811) (lf 15503515811)) (node (lf 16443416773) (lf 8117288053041151606810) (lf 16443416773) (lf 16443416773)) (lf 70926889590849) (lf 900815593455075356))) (node (node (node (lf 900812293645844612) (lf 9371954890327439704108) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751783081) (lf 8117360100739585015816) (lf 106114751783081) (lf 106114751783081)) (node (lf 128108474425509) (lf 8707854082677108604960) (lf 128108474425509) (lf 128108474425509)) (lf 3244369)) (node (node (lf 85232590957989897410068490) (lf 98415418392584) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126003273486450842) (lf 720652913575460876) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69826438291503) (lf 120959433146436) (lf 69826438291503) (lf 69826438291503)) (lf 98966650126366)) (node (node (lf 123705863954585) (lf 846766897885577252) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 846764694902669326) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445854497302812360888) (lf 1153029265337073732) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 139652204838996)) (node (node (lf 97318121824393) (lf 135802840268868) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376087579) (lf 7231916395095520575514) (lf 6376087579) (lf 6376087579)) (lf 1157563659344150720) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335429) (lf 8264916051025648255006) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 8707493781512778776584) (lf 33538393350181) (lf 33538393350181)) (node (lf 53332690001951) (lf 8560280126788628873242) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 1215997189164187654) (lf 9298276008120105762874) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12685058213) (lf 9445723832432693313544) (lf 12685058213) (lf 12685058213)) (node (lf 1108013067185963174) (lf 792723699739787300) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3457393)) (node (node (lf 121506840682651) (lf 1112518859728715788) (lf 121506840682651) (lf 121506840682651)) (node (lf 95507501207548606221221916) (lf 792710505600253964) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657707057) (lf 15570157672) (lf 8657707057) (lf 8657707057)) (lf 98967589650476)) (node (node (lf 55528894341157) (lf 2023504) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910645915652) (lf 882802288551657486) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141304224653501) (lf 1062970465587019868) (lf 141304224653501) (lf 141304224653501)) (lf 9150548914451132366872))) (node (node (node (lf 1155205) (lf 1035937876733116456) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 6936696422425988169736) (lf 103915460010125) (lf 103915460010125)) (node (lf 8657838173) (lf 103364830920736) (lf 8657838173) (lf 8657838173)) (lf 3424553)) (node (node (lf 954848893111255172) (lf 9298185950421209350228) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 2023615) (lf 990868890009583628) (lf 2023615) (lf 2023615)) (node (lf 136904835670185) (lf 1153011673150914596) (lf 136904835670185) (lf 136904835670185)) (lf 3359103)) (node (node (lf 121508719730829) (lf 16577151002) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564735) (lf 1044912086343876620) (lf 1564735) (lf 1564735)) (node (lf 1728691) (lf 990888681353740336) (lf 1728691) (lf 1728691)) (lf 138550143057966)) (node (node (lf 8412526040113556504708) (lf 974958) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 22549364817) (lf 1062970465587003406) (lf 22549364817) (lf 22549364817)) (lf 1153061709118619838) (lf 6641602571436743295004))) (node (node (node (lf 9740061028098481635332) (lf 9297996777246626889772) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12752117926) (lf 96766150443016) (lf 12752117926) (lf 12752117926)) (node (lf 6778806307) (lf 8560136014899087638560) (lf 6778806307) (lf 6778806307)) (lf 3547567)) (node (node (lf 10805780631) (lf 16576544819) (lf 10805780631) (lf 10805780631)) (node (lf 16711688377) (lf 8707556834106585333772) (lf 16711688377) (lf 16711688377)) (node (lf 13429788191944845590572) (lf 129754184122416) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 105563585773596)) (node (node (lf 104464343359638) (lf 87968916832288) (lf 104464343359638) (lf 104464343359638)) (node (lf 9371810785588751483038) (lf 9445795892225754628108) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443547829) (lf 1062952873400975420) (lf 16443547829) (lf 16443547829)) (lf 138551351017536)) (node (node (lf 8486285992611741450374) (lf 1112510066856788028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8120885333) (lf 6936714446720102334490) (lf 8120885333) (lf 8120885333)) (lf 8658034753) (lf 9297942725255005323292))) (node (node (node (lf 106507) (lf 9298276001523035996206) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 8117414143935113560072) (lf 105564995961004) (lf 105564995961004)) (node (lf 130307766132933) (lf 1044923081863004192) (lf 130307766132933) (lf 130307766132933)) (lf 3178845)) (node (node (lf 102265051635858) (lf 1112473779751305228) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738222026797) (lf 8117306059743079727116) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449976881) (lf 13154238532) (lf 7449976881) (lf 7449976881)) (lf 123155906297886)) (node (node (lf 123708011454617) (lf 98417297309732) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 87968312459278) (lf 141300197728417) (lf 141300197728417)) (node (lf 8523849851) (lf 120952588042320) (lf 8523849851) (lf 8523849851)) (lf 125359358771296)) (node (node (lf 97318121808009) (lf 140746079264848) (lf 97318121808009) (lf 97318121808009)) (node (lf 53332555767837) (lf 8707655920994969059354) (lf 53332555767837) (lf 53332555767837)) (lf 3547567) (lf 9371909845535072895004)))) (node (node (node (node (lf 89070240841860) (lf 8412670147600688250910) (lf 89070240841860) (lf 89070240841860)) (node (lf 59927477755949) (lf 9126920200) (lf 59927477755949) (lf 59927477755949)) (node (lf 1843297) (lf 8707908122574102265882) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 1237139) (lf 9150593972437638709312) (lf 1237139) (lf 1237139)) (node (lf 417831) (lf 8707908112678497615880) (lf 417831) (lf 417831)) (node (lf 57731273498665) (lf 792723701753053220) (lf 57731273498665) (lf 57731273498665)) (lf 3408249)) (node (node (lf 103914386186381) (lf 417806) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665325) (lf 8707655913298387664908) (lf 103916399665325) (lf 103916399665325)) (node (lf 2023669) (lf 8707709976285125509168) (lf 2023669) (lf 2023669)) (lf 116559775957036)) (node (node (lf 99517413499043) (lf 770099) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358554259588) (lf 1062946276330831886) (lf 125358554259588) (lf 125358554259588)) (node (lf 139104664395965) (lf 1044956067211837532) (lf 139104664395965) (lf 139104664395965)) (lf 8264852999531353325596))) (node (node (node (lf 1613957) (lf 9371900844932887904296) (lf 1613957) (lf 1613957)) (node (lf 846773498580074636) (lf 8707583853505326350344) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 70925010313249) (lf 127554087092256) (lf 70925010313249) (lf 70925010313249)) (lf 3309873)) (node (node (lf 954862087519273092) (lf 9372062998708729348180) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 9076653869361316282518) (lf 76973196034060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117020816129196200) (lf 9445723847825856102436) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473791)) (node (node (lf 18144022421519) (lf 882803943590625306) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341883) (lf 8560280119092047478796) (lf 8523341883) (lf 8523341883)) (node (lf 8389566565) (lf 1044931877553291312) (lf 8389566565) (lf 8389566565)) (lf 123157382692916)) (node (node (lf 3154452519) (lf 98418102616112) (lf 3154452519) (lf 3154452519)) (node (lf 117661972979858) (lf 1062977062656868366) (lf 117661972979858) (lf 117661972979858)) (lf 70927023841401) (lf 7822194192156302082076))) (node (node (node (lf 1188972293469052932) (lf 8265096202707324796972) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 35737416622121) (lf 120955406614536) (lf 35737416622121) (lf 35737416622121)) (node (lf 126459139874978) (lf 8117450185926272122912) (lf 126459139874978) (lf 126459139874978)) (lf 3260741)) (node (node (lf 12416458905) (lf 806229004821676040) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751533025091634) (lf 87970325725196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15906668716) (lf 12617121852) (lf 15906668716) (lf 15906668716)) (lf 123155772080156)) (node (node (lf 53328528793629) (lf 1062937480237834272) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 792718200033984526) (lf 70922862567457) (lf 70922862567457)) (node (lf 974951) (lf 1044942872669454404) (lf 974951) (lf 974951)) (lf 15436677222)) (node (node (lf 57727649128485) (lf 1062952873400696883) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120885273) (lf 96767358402586) (lf 8120885273) (lf 8120885273)) (lf 141304224751841) (lf 8412553052910864777244))) (node (node (node (lf 24740957888517) (lf 1008916279774150708) (lf 24740957888517) (lf 24740957888517)) (node (lf 434227) (lf 882780299124572168) (lf 434227) (lf 434227)) (node (lf 134706081079493) (lf 96768029491236) (lf 134706081079493) (lf 134706081079493)) (lf 3342685)) (node (node (lf 33537319477275) (lf 16577036300) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 738667312084975628) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657952849) (lf 15570108496) (lf 8657952849) (lf 8657952849)) (lf 139648580960286)) (node (node (lf 1008911880453079196) (lf 1112518861339328548) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197630113) (lf 90167335747598) (lf 141300197630113) (lf 141300197630113)) (node (lf 16980598971) (lf 1153042459476590672) (lf 16980598971) (lf 16980598971)) (lf 126459138850916)) (node (node (lf 128104447385737) (lf 1112516666074136668) (lf 128104447385737) (lf 128104447385737)) (node (lf 12839366271999406669852) (lf 8707709964190497603610) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3227913) (lf 9371954881531346681884))))) (node (node (node (node (node (lf 155655) (lf 9150620974244193681436) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 127555362209896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 139103322218653) (lf 882790196742488090) (lf 139103322218653) (lf 139103322218653)) (lf 3260685)) (node (node (lf 94568470126724) (lf 8412670162993851039802) (lf 94568470126724) (lf 94568470126724)) (node (lf 1532083) (lf 1044909887320621064) (lf 1532083) (lf 1532083)) (node (lf 8707908163813707907236) (lf 11006623780) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391845)) (node (node (lf 33537319477261) (lf 990890333708189708) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977645) (lf 120955675049996) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726385) (lf 127558113624156) (lf 7315726385) (lf 7315726385)) (lf 123156577386536)) (node (node (lf 15235080355) (lf 12616958003) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933327044768) (lf 655374) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68726792364093) (lf 1062977062656868432) (lf 68726792364093) (lf 68726792364093)) (lf 139654620758136))) (node (node (node (lf 2483134469) (lf 7822194198753371848744) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 84671522357256) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510338129) (lf 7231862355198526914592) (lf 6510338129) (lf 6510338129)) (lf 3211553)) (node (node (lf 12147957907) (lf 1035953272043389028) (lf 12147957907) (lf 12147957907)) (node (lf 1515671) (lf 1152996279988371464) (lf 1515671) (lf 1515671)) (node (lf 7047258153) (lf 882795693226885156) (lf 7047258153) (lf 7047258153)) (lf 3219847)) (node (node (lf 14832378013) (lf 120958292295694) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472861) (lf 882782498147827724) (lf 139101174472861) (lf 139101174472861)) (node (lf 2056439) (lf 8707746005082144538672) (lf 2056439) (lf 2056439)) (lf 136350985551916)) (node (node (lf 125906229502117) (lf 16577790056) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 103361475477518) (lf 15638012101) (lf 15638012101)) (node (lf 9335178535360133824700) (lf 127550731649118) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 900812294920142876))) (node (node (node (lf 2617368583) (lf 9298194933431208296488) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 6936714436824497684488) (lf 1433647) (lf 1433647)) (node (lf 141302345474209) (lf 792721500716531744) (lf 141302345474209) (lf 141302345474209)) (lf 3359035)) (node (node (lf 10671546515) (lf 9372063005305799114848) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 6493947545257412608012) (lf 8120639529) (lf 8120639529)) (node (lf 7315742821) (lf 1153011673151160356) (lf 7315742821) (lf 7315742821)) (lf 109964048228416)) (node (node (lf 52231030431759) (lf 1112516661644951578) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575583) (lf 1062926485121908748) (lf 12953575583) (lf 12953575583)) (node (lf 16712114405) (lf 1062946276465541168) (lf 16712114405) (lf 16712114405)) (lf 123157785346106)) (node (node (lf 11342766215) (lf 1062946277069520944) (lf 11342766215) (lf 11342766215)) (node (lf 14295916741) (lf 6051252716781923729434) (lf 14295916741) (lf 14295916741)) (lf 8658083937) (lf 9297933718055750565916))) (node (node (node (lf 110512261243017) (lf 8265105209906579554348) (lf 110512261243017) (lf 110512261243017)) (node (lf 11215908654132681343016) (lf 140746616209416) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64328208785445) (lf 87968312852512) (lf 64328208785445) (lf 64328208785445)) (lf 3342667)) (node (node (lf 17044376608787) (lf 135798813491208) (lf 17044376608787) (lf 17044376608787)) (node (lf 138001394393243) (lf 8117288045344570212364) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523735143) (lf 12617367612) (lf 8523735143) (lf 8523735143)) (lf 139648446742556)) (node (node (lf 10625756967207516225560) (lf 12013830180) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744829) (lf 84669777526798) (lf 141300197744829) (lf 141300197744829)) (node (lf 8658034793) (lf 990899677543759940) (lf 8658034793) (lf 8658034793)) (lf 125358553464916)) (node (node (lf 89464347826477860678582280) (lf 1112510067393658948) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1549304248956256280) (lf 127553684439066) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1157564759124410560) (lf 1026930676673052700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372080982320913285148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123400) (lf 140754065293422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 138553499295900) (lf 1062934181703188506) (lf 138553499295900) (lf 138553499295900)) (lf 3211535)) (node (node (lf 94568470126724) (lf 9298167921729048674362) (lf 94568470126724) (lf 94568470126724)) (node (lf 103916265447589) (lf 8560280116893024223240) (lf 103916265447589) (lf 103916265447589)) (node (lf 108203214782563847118798886) (lf 140748495257636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244397)) (node (node (lf 10478164998020239958042) (lf 1112516660705427468) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311917) (lf 9396142092) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657903697) (lf 15838576734) (lf 8657903697) (lf 8657903697)) (lf 138549740404776)) (node (node (lf 55528357404707) (lf 16577495108) (lf 55528357404707) (lf 55528357404707)) (node (lf 1459221260487139394) (lf 15838576654) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139105067180253) (lf 1153051255569743952) (lf 139105067180253) (lf 139105067180253)) (lf 8265096191712208519192))) (node (node (node (lf 1122437) (lf 9297996775047603634216) (lf 1122437) (lf 1122437)) (node (lf 103915728511117) (lf 8559982879317617229832) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332689952801) (lf 738678307201253408) (lf 53332689952801) (lf 53332689952801)) (lf 3309861)) (node (node (lf 14295670937) (lf 9150548947436481200212) (lf 14295670937) (lf 14295670937)) (node (lf 1466519) (lf 792710503452491788) (lf 1466519) (lf 1466519)) (node (lf 136904835915977) (lf 1044925280483409956) (lf 136904835915977) (lf 136904835915977)) (lf 3441021)) (node (node (lf 12684861581) (lf 16576790542) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 882782500161093644) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2056403) (lf 1044931877553176624) (lf 2056403) (lf 2056403)) (lf 105564793733166)) (node (node (lf 8412526040113757855906) (lf 16577822828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127556839309448) (lf 7382630414) (lf 127556839309448) (lf 127556839309448)) (node (lf 115457138711704186634747966) (lf 1062977062791118952) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 9297915703657241051164))) (node (node (node (lf 1237127) (lf 7084360466799689891884) (lf 1237127) (lf 1237127)) (node (lf 11812593830) (lf 8707601867903835865096) (lf 11812593830) (lf 11812593830)) (node (lf 17181712544) (lf 8707655924293503942688) (lf 17181712544) (lf 17181712544)) (lf 3350935)) (node (node (lf 1677910025) (lf 9298276032309361573990) (lf 1677910025) (lf 1677910025)) (node (lf 16711622837) (lf 8117261023746805940236) (lf 16711622837) (lf 16711622837)) (node (lf 7315693613) (lf 120958090969136) (lf 7315693613) (lf 7315693613)) (lf 92369446043676)) (node (node (lf 87971601793174) (lf 10737836064) (lf 87971601793174) (lf 87971601793174)) (node (lf 17114325179) (lf 1044912086746726412) (lf 17114325179) (lf 17114325179)) (node (lf 16980549845) (lf 8560280145480326545468) (lf 16980549845) (lf 16980549845)) (lf 13423345728)) (node (node (lf 11745419399) (lf 1153019922709741616) (lf 11745419399) (lf 11745419399)) (node (lf 1098999269653364932) (lf 8560009910810986151962) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8658067553) (lf 8264925057125391384604))) (node (node (node (lf 7379454317793297612932) (lf 9372080991117006307372) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751766697) (lf 8560081958509419560968) (lf 106114751766697) (lf 106114751766697)) (node (lf 130307497681093) (lf 990879886334459936) (lf 130307497681093) (lf 130307497681093)) (lf 3260753)) (node (node (lf 102815008776339) (lf 74774777544712) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004372998078618) (lf 90169349013516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449976937) (lf 13154107460) (lf 7449976937) (lf 7449976937)) (lf 102265185058846)) (node (node (lf 123708011454623) (lf 90165322604580) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 87966299193358) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153058410315284664) (lf 1044942873072304196) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 123159664394326)) (node (node (lf 128104984289447) (lf 120952453726259) (lf 128104984289447) (lf 128104984289447)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 3162371) (lf 9298113862040845713436)))) (node (node (node (node (lf 1204359) (lf 9371720695450234617886) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 630578722004631560) (lf 26941055082509) (lf 26941055082509)) (node (lf 69825498701855) (lf 8707854079378573721626) (lf 69825498701855) (lf 69825498701855)) (lf 3358995)) (node (node (lf 1215997190170861578) (lf 9372080998813587701818) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16443154597) (lf 1062924286098653192) (lf 16443154597) (lf 16443154597)) (node (lf 1908841) (lf 8117360116132747804708) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 10537361549) (lf 76973800800268) (lf 10537361549) (lf 10537361549)) (node (lf 95509714816837451367415836) (lf 8117360102938608271372) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13577380159482921549872) (lf 140753058660456) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 102266124582956)) (node (node (lf 88253503491431971867082756) (lf 14764703795) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561655931012) (lf 990888681219162126) (lf 116561655931012) (lf 116561655931012)) (node (lf 141304224522429) (lf 120953661800540) (lf 141304224522429) (lf 141304224522429)) (lf 9150593950447406153752))) (node (node (node (lf 11074117765) (lf 1117002670025932840) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 720650712538939400) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510321697) (lf 107762877497376) (lf 6510321697) (lf 6510321697)) (lf 3457321)) (node (node (lf 954862087519273106) (lf 9150621005030519259220) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1368215) (lf 76972122292236) (lf 1368215) (lf 1368215)) (node (lf 1117020816129425608) (lf 8560280132286187012132) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3383707)) (node (node (lf 1302559) (lf 1112485875318915098) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 76973196574732) (lf 4362592303) (lf 4362592303)) (node (lf 9224480056518695862450) (lf 8560280138883256778800) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102266661453876)) (node (node (lf 8412526040113757855876) (lf 17180917811) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5704933395) (lf 120953661784078) (lf 5704933395) (lf 5704933395)) (lf 140754603131070) (lf 6862963500321660567580))) (node (node (node (lf 1188963496369373188) (lf 8265006130714777223212) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450033) (lf 103363220307976) (lf 1450033) (lf 1450033)) (node (lf 15504023779) (lf 8707709967489032486944) (lf 15504023779) (lf 15504023779)) (lf 3178821)) (node (node (lf 10268893321) (lf 806221308240166920) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 693631315811188748) (lf 12416524441) (lf 12416524441)) (node (lf 139104127590573) (lf 11812061232) (lf 139104127590573) (lf 139104127590573)) (lf 13423050780)) (node (node (lf 104464276209814) (lf 990879885126164512) (lf 104464276209814) (lf 104464276209814)) (node (lf 1581121) (lf 1152998479011627020) (lf 1581121) (lf 1581121)) (node (lf 16443416757) (lf 1044938475025793084) (lf 16443416757) (lf 16443416757)) (lf 139650862661696)) (node (node (lf 1384489) (lf 1044938474622779443) (lf 1384489) (lf 1384489)) (node (lf 5839167513) (lf 738675006653104154) (lf 5839167513) (lf 5839167513)) (lf 8657838145) (lf 900822190524940316))) (node (node (node (lf 122891) (lf 9372080992216517935150) (lf 122891) (lf 122891)) (node (lf 105564995961000) (lf 8560136001704948105224) (lf 105564995961000) (lf 105564995961000)) (node (lf 130307766132901) (lf 9445777888822361391136) (lf 130307766132901) (lf 130307766132901)) (lf 3195229)) (node (node (lf 102265185853586) (lf 1112477078286237708) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738222026781) (lf 738667311011233804) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657952873) (lf 140750642741316) (lf 8657952873) (lf 8657952873)) (lf 125354929586206)) (node (node (lf 864779649745649816) (lf 1062939679261089828) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 11006148622) (lf 106115288670369) (lf 106115288670369)) (node (lf 8389615675) (lf 1044956066809086032) (lf 8389615675) (lf 8389615675)) (lf 136354475212896)) (node (node (lf 128104984289445) (lf 140754065293392) (lf 128104984289445) (lf 128104984289445)) (node (lf 68725987057693) (lf 792718204194914330) (lf 68725987057693) (lf 68725987057693)) (lf 3383707) (lf 8412724189696705167388)))) (node (node (node (node (lf 1089541) (lf 9150539910550412492830) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 1044909887320080392) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510338141) (lf 1044919783328120858) (lf 6510338141) (lf 6510338141)) (lf 3277083)) (node (node (lf 1269907) (lf 9298167925027583557696) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123072213014) (lf 1044909887723470856) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8121032807) (lf 8117414159328276348964) (lf 8121032807) (lf 8121032807)) (lf 3424633)) (node (node (lf 121506572230797) (lf 1466382) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021045) (lf 792710507613519884) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056437) (lf 882802289357127728) (lf 2056437) (lf 2056437)) (lf 117659287601196)) (node (node (lf 125906229436579) (lf 2023518) (lf 125906229436579) (lf 125906229436579)) (node (lf 1892553) (lf 96764405612558) (lf 1892553) (lf 1892553)) (node (lf 139104127525053) (lf 9445777921807710224476) (lf 139104127525053) (lf 139104127525053)) (lf 8412426952121298173980))) (node (node (node (lf 13221798021) (lf 9298167911833444024360) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877965025444) (lf 720650714552205320) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8657838161) (lf 129753110380576) (lf 8657838161) (lf 8657838161)) (lf 3522869)) (node (node (lf 2080579607) (lf 9372081013107238862932) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 1152998479010840588) (lf 4362543157) (lf 4362543157)) (node (lf 1117020815994978472) (lf 1062939679261442084) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539327)) (node (node (lf 52229017165839) (lf 84667764465690) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228243487) (lf 8707854071681992327180) (lf 4228243487) (lf 4228243487)) (node (lf 8389566549) (lf 1062946276331208752) (lf 8389566549) (lf 8389566549)) (lf 138550545711156)) (node (node (lf 6912548903) (lf 1044931877552939056) (lf 6912548903) (lf 6912548903)) (node (lf 1744981) (lf 127550731649038) (lf 1744981) (lf 1744981)) (lf 8658083965) (lf 8264916049926136627228))) (node (node (node (lf 92919001325703) (lf 8486457131592242069548) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719401) (lf 9127575560) (lf 3288719401) (lf 3288719401)) (node (lf 1876069) (lf 882793494203629600) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 12416393353) (lf 9127223304) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 6493974566855176880140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16913375404) (lf 120958896275516) (lf 16913375404) (lf 16913375404)) (lf 125354795368476)) (node (node (lf 53328528793625) (lf 1062937480976498720) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 846761396367736846) (lf 70922862469153) (lf 70922862469153)) (node (lf 2040055) (lf 1062957271447371844) (lf 2040055) (lf 2040055)) (lf 16644636792)) (node (node (lf 31338833158153) (lf 1062952878165819452) (lf 31338833158153) (lf 31338833158153)) (node (lf 8120967253) (lf 103364428267546) (lf 8120967253) (lf 8120967253)) (lf 141304224751809) (lf 9150422815860589019164))) (node (node (node (lf 1206980094170578948) (lf 9298167918430513791028) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 483379) (lf 8560172030501967134728) (lf 483379) (lf 483379)) (node (lf 134706081079461) (lf 103365099356196) (lf 134706081079461) (lf 134706081079461)) (lf 3162463)) (node (node (lf 51129505521691) (lf 1112485874379390988) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 96766418878476) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657952817) (lf 15838576720) (lf 8657952817) (lf 8657952817)) (lf 95668786282536)) (node (node (lf 1008911880453079192) (lf 98417297440804) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 1153011673150554126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114816699) (lf 127550328914000) (lf 17114816699) (lf 17114816699)) (lf 136354743648356)) (node (node (lf 101716705222793) (lf 120958292443228) (lf 101716705222793) (lf 101716705222793)) (node (lf 12839492374438441861148) (lf 846761399723458586) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326217) (lf 8486529180390187106332))))))
set_option maxRecDepth 524288 in
private def p22166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a0f6c1ed03fe0af2341c0430c02370404a463f804218fa33fc0751c15199603a8e0e8cab0e2c72d45f3871617ca2d8c02f1c6901e603c8e1687cb0f943c6455d8aba36ca247c55d091d0e461c58390872b0e2c1ca438f87160e3a1c9c38b07250b8613f82e08ad315642b4455b8ab616c22d7c55b0b5d03b603c80ec81d701e4075409780ee025a146c27d0519024603b8090812701dc049407f80ea01fa041c0750105021603a80848c9f0a1c724464b8caa192a311c6550c450a7e350829e8c2b193c30a43b38d4e0eca007c6a7001d18b6353862c8be31ab42f846638d5a1aaa326c6ad0d0d1926356864881371adc04d46398d6e18e2322c6830c99186635286188bdf1a942f746438d4a19fa1d9c6650765186633183b2853f191414f46178c860a7a04dc617013517c630c809a801f17c400745ef8bde003a70dc0330731372e2af8e1a87770d0471840c98776032216cc2d91b9537862af8de09bbb157c6ee45738abe15ca6efc5631bbd16ce2b085b285df0a1c17745b98ac216e22b8c55f0ae115b62af856c8ad7157c2b545b78ac216da6dcc5631b7112562b1849483130a240c44db78aca36da1e8c56507a11e3e259878e9cff0af406e8293016511e632c85fa88d711ac23c85369cfb111c1be8e7b824e39e606d81809cdb036c7364e7786ee39ba73ac03b036117ce014822508ca17ca739c0770bf6183c02b80931ce3033409b81789cdf012402582bc9cdb39b405a463f9c6e015c162863e9cdb005c0344e6b8256380e01680888bff193c2ff4073844a31fa038c071002201ca629c58707fd06de068843702d106be0db8015035d2c8601485f2840b081415e461d8d4e1872570c01b017119de701867695932f2c5708ac901fe2c825e5cbcb01f604245fc4bcb98a6040c5e54c13843e2c02349c5fb0c071a9c301435f86be33a233dc03f0731197633d86930cb92b466098b3b020a2b42609c101021a304a734c02f00d1399e30186a70bf62f360688056959f2f3408380fd02162b3a5e6cbcd021a04145604bcd95ce04045e6468b8d421a2a732c2930359398e01a8117013e02ea730c0190361397e00c81ac9cbb0eb43484e5b805211842f94e59886e0ff272bc13b085603440b1405d9c8219aa02dc05d0002016a707c3c31c1d39561e484089ca700f41ce42eb850e0baa728c6710c57193c3154e4f86b60592726c1270815392e06680b49c9315f41754e4781a205a2722c42307fd390e06d806a8c17193c30546298d2618a2720c6a70ced38fe01c847b073138f604f80f29c7704ac0444e398042020271bc02100b1187e349861e9b3300cc037448d8a9212340c0437b86da0dec15e4d8585160a2400e4c6988661104634463d8d0618f26bec671076910d621a8d7d084e10cc6cc4d7d886a35f420f8d84886b10a421f84351ae938d610280df00dd1a4601e83c9072d190634186908b6b00fc1cd40c981920f4218ec561069e1902174c5610b690a66143831d05320ba401d819d1c67027c00e4e318aea156c2df84eb0b5d38be02b860d8c1a1a942fc4e2d854e0a8c0ab4e2b808638a604086030d4e17ec02b46678cce0eca713c38b00520ed41c88e258cb219aa711c0291c43020470fc3b51c3b182c32786708d330d241c0456f8abe15ba2fec6990bf91a36353868c9b9b157c6e64e1b85b6373216fc27f01d20b7a70cc27f05bd1ad635b86b49c2f0fb40a180ea9c2b38240404e138c1e196635386589c23186c3004e0f8716382e0148e0b00fd38361c580811c170e44704c60b0c9e1982323c6b70c8d381e2a682d1050a0c940d282989bf7157c16c8dfa9b97157c259856c8d2f157c6fd463f83ca0a7c6e586308beb17d431f457b8ac215ec2d9415382a6079a31bc6970c6d194e329869f8d421a7a0a9c6370d2e1a8a0a7c14f0566054a702c6031c071a9c3134e01982a2cf407d8c6a9bff157c2a582cf0ad919062bf85b48bef17dc320829e9bfb194c31ac6a10c6937ee2a2856c8d2b1a5c34a4df98a620af263ec285053116a663e8cd5044a2bfa16ec2271991094613f82dc849f093c15882508b4b16a428f85a485db0a1c2be82ec818b159406283b907a11e3e2af85470f1d1e4e14382e88a9f153c2d34651866e0d8414f8dcb0ca112362af8792890f158c0e6845b09290e26243852109190e161c482a3070937de09383c9081537d62a984829be70b5c1074df181c637be0918ded806a02221bcc37906d60af26f5c239006e022a347c68f0cb71a6432d4de985a2083c6f3c2b10701379601a8131011115ce16a85729bc700e41cc47958abe1e523cbc03901151e5616c85728f23147c29783ce842308ac045420b84160a94108478f85b215c21e9c78f0f221e541e987969bc30b6c2b9479385b615c23c7c78d0f260f543c7478d87b20f7c3c64ddf83a2115c24a4ddd8a8e15aa6edc38b08c200941c945f3810218142f9865b072537663038dd78d2619ea6eac38b08ca00ac1c94dd38046078402c4dd181b602ca317c6830c5d373e1248094810301d40404dcd8a8a15ba04ac0770129372e35b86409b930d1412a4dc7848e09ca6e2c1fd00d9370e3008dc18d4a18326dfc0d90579186e352861a9b7b1874353860e9b77158c0e482bc908b126425388449b73072424a4db7818a0f426dac20103de0af26d9c453091d) (ReplayFast.packedGroup 6 0x387c6fe46db8dc61b641ea86da9f5b010c30b80569e1b00447864e29808600847144fab8dc60f7c36e4efd81ea3bf40794fa988820ed27d3c03b0172006c0d94fa5885e0ed217ac2f50e713e8e20e83b49f33050c35b48ab83ae016a427c2210109213609980b68f7304d404742fd807e0e7217bc84d05ee1ed417987b885ef213417b82fd109d20de1138f98906b22ac41b849f1069216e0218f5900b1216642c84a510b53e866898f9f844e338a428c427076921363db884d061221427cec21b05ba33527cdcaf916393e661108c8a9f2f030c0ab4f95804a3a4c75d4f93824e0f2401e80ba9f230e4c776ce2507693aee01280569c5f00a40404e0d808638bc04a4dbd89561c2268ec12d1937165c20646a18c36370435040799dc201e430780031d7532460148eec9753089c1128c9095f32be468e822119352be610d82171941085610a8afa87b31c8438f83d90e4d230657c8465169902460218090916715d47a1858d0cc61ae21b0c33704ba06f41b048af9ab6050c5d441dd83c6077452745f58bea1aca456c6470d5122ae25584a111550f960148e0c87bb010c02c43db807602ca03ccee11b7a01e21e9c3d307ba0f941ed83d711650f9645783e111810f761f183e507ba22b279dc03b016e02d41428f3a906720cc25384ab115120ce41b84a510653a660218e990c013e3e34380ea9f1b37641fe4f8b8cd63e127c4c3e907653e1e30286030cb619ac1c883b5077e10742064f8588660ed27b8c6031b823dc403f406b8196030c0354f8380523d6a796c02d1e593e062d6841a9eff19742004f7d81ba0ddc0c04f7b872219741fe4f79813e052c0a48f731cde3ae27bbc0db005e0da41b883771daa39bc04e8eb89eeb008402186ab012638dc02b833f017e09640de863e9ee7037c14880b29ee300040494f6f88660f0c1da8e2507213db60818dfd805201fa1b0c2c106c1072e00e8d8503960af21b0c1e71bfa0d827b5c3410b5d3da6008801903693d9e095840a96430e2c5904f658af238627a1c5750b5d39161f48e449e5f009c11280808c6b18d4357464d82123d0c7a246338b02137a108c037042111a67978e3c83cb0794234864d0c653d8e01a8131011d3d867a583b48d7f0f3435f4f5f9eba38747a24f5d80423d6e084807e8c2f185c1da4f599d3217e2761c4771d853d5e2af84b89eab07dc11682789dbf164c76f4f5386fa09e27a8ce990cd13d3e21d81391e9b3d241da4f4b8c2a19c27a4c6691b821ada7a3c13901253d1621d83b48c2f17fc33845f1801e17c430b4f1389023c4a7a1ce1d00fd3d0602e84029e7f38740404e83804a3a0a79ec6590721384e70983929cc700e47314f358aaa3cd279dc09d05793ce60eb82729e6f00ac23283949c9700941c88057077e392a748c6590725398e04f8e631d22023a79ac1a718f910ae068842a9dc70eb47714f338492025a798c0f51dee03ca31ac63503cd3cbe1a680f49e5b08cc0454f09827e10947844f2b8c2a19f2794c1390d6d10ae021842a9e4f11ec0d94e598786396222dc1cd08b60622792c3a90d2108160f882049e473b5c0424ea9884a3aa2790c11b1e3f027c07a4f1d8bf6180c70b4f1b88f6382a78cc19f00393c5e04c80ea9e2b04ec1f680ea9e2708b40d74f118086399a30fc3eb0272187c0754f0f81be39ba786c01903653c2e2fb863103cd10ae09f842b1e133bfc783c1630c52184a782c5f91b823bfa353c11b0d4d3c0e06b82bc9e03014415e4eff827e024a77ec34d05d53bee0498dc300fd3be62cc83cb08213bde1a6864e877b0ef429b4ef5875200f41e480b50176030c779c2cd01c53bc60688e489ddf00a42308eed9dae01fa775c42307f53ba623a8de29dcf08e401b808e811b08cc0464ee5842e0202764c54b1d913b8e23a8e1a9dc3050c04b419b833600722abc0b30aae02d276fc447081d3b7601482171db7118c76cc0811daf38241c94ed5816602d42ab8c7c9da7036c71a4ed18b26137a750c033090208b40fa81b100323a82767c60b0ccd3b3623a8e0a9d97117c1c940559d1a183402a445d830a124422e4ec9859e15ba1dec0a10779082e10587049d8f006c0d840bd890219ea05bc0bd002602da349ce390d2638da762c02103c23a9423c8e368d131a2432684689d8708b40fb8ec1807606c400d80b49d7f050c0494ebd8902382a75dc60301093a6e0198e9a9d7307b40344eb78b26136275ac3a90902386a759c03301b63a6a758c2330f2d3abe01f848107393ab61a7857f0b71125622b84949d57075c05881ae9d530fa41fe4dbf81c236fa74bc3e91d2d3a9e305807e9d4b118c1c94ea383220e4a750c0db00d13a7e301807e9d3b00dc11580869d370ea4026806a9d333704049461f8c3e184c0494e97883e0ff274ac04d00393a4e23c83929d2302d42aa81a7059a31f2747ce6f00d1022601c80889d1b010c6e74e8b848609e2744c4a700b13a1e0888e3c9d0b080c13b4e8387860e42740c18300391afe1e385368c97192c35f4e7f87620ffa73bc1110d4d39a601d8e7e9cb70a7c35d4e35806238d2724c04300ad38d60fa80689c630da473b4e17804201fa707c0db1cd1382e01e83c9073936ce01483908f1b0e9c34846b78086024a356c0d501ba0af2355c04301291a9e04f80b48d4b15fc1a782ea8d43050c03c8687800e)) (q (ReplayFast.packedGroup 6 0x400e1f580ff07f9028e06180a301e5400611a8fd69fa7190426a4f9d813e04641ed443d887a3c661ae81649d8f06ac78c401380263b1a5e5c1f3052606ba567c07b159e2f2a3bec77d093e1dfa7b9cdd901093d9614a81251eaf0dc41994ef598b204346374e09810a38241c84ea99d52323275cc37106fa33a2754c22119cd398e118829c9b8b290421c8a389a3b28fc27e8a40981731ec2168c7095c30424754449189223e92455c29515c206bc06688aa851f07cc1474bc787d60fa46054ba985160a1c07a40c7818e030c1ed4ac99856040c5e349ef807606bc0da81d700360f6c05d80cd077e016c23c8fc6923b0f0c1f24199833224724dbc1f900d1267604f81191339268604f899d80760a5405d49978296402c73443e78ace0f9a147c28f035d0bbe2aa8c7c82270cb408982ee932319b481449878ac63d5a4c1c5ef0bf125ae1c98e252051187e07f861e92cb3bd434849578af62b224a7ce63073925060128bcc927f08b44f749318b96400a46fc2f11f39235610f8ba885bb087c16e47b5805e3dca039c22700e51e260158ea48507008c752409b8506026a322c3472021070624c81c08c6b00c47e9462f888e34722eec33d1ec9162619290008a8f17746e5451b80720e5a064c56501910b662a382d88a33167c18bc23109bd0c5614a81ae833306644d889830a02264214ec59f09b506660cc82311fd6265a140c7870eae17343c4427b86e209e20ccc98700520e2c03b8283050209ec10d80810c0217bc46f89b103321ed213dc27b13050666026819905370eac13ec0311b890666029827b130e2674262904900520e2c03b8283050223540cc80810c0217bc0208931129e0eac82641998052020430486450c5e40ec13e819912d509f614d851b053a146413f828104fa041c81d8317062a25ac1ae81970c6a162246ac22112c909ee13d89b10f6b268427c8990892338941c9419988c6066213dc029071601dc141828104f61ed410984908f6b09ec4c38991132e1ed44b2847712ad1ed6014838b00ee0a0c140822109230204828860084f7080c13d8213045a0eac1c5802900ee0a0c14080810c0217bc020898712ca066422f899d09761244249802f031238cc498427b930e267413d827d128227bc4db88d5127e25bc02683ab0442046c2d88ef91d7231f44a981070f6927be101803108ee06c426d8593075600644f74faf9d9212e24f7d05700dd26de4a08965130e066422f895789b626c42c984fd136d06660148221033202024a0c987133a41244a089ef009a0eac8268957020e11047d7505d818605524cec99d0202261a82dc43f1c4d26766fe86010d4226724cbd049132d416608a840ea0af372c25f4253868a094a82ac66b1f51414e2cf9038833318243178198a0a317bc46fc04311bd413e275841aa09b3a1c0a581491c860552822c03b2089412e1df9046a077086c81d504980523dbc4c85047805e036c73b4ff980623fe2256c457095a36e275cc09f01ea38f41a6802f01b63f6c75c4fd780763f5a822c2952016410e35683daa08311ec2da4199850209f40138198a07f00e4047503d823638f270dc3a91c3540ee13f827d020e0d6c18a50398242104281bc11305c6052c07850358476022a721c02f1c8540ce0178e6ca06300a47b744c7898e1862817c3c31d2d40b632b86611b8217fc7ba4e73808639ca815c0a7003940a621083b4a04f0efc1f2502580863bfa811cec9097d40860848664a03f193c26f4f0580863c145e6501d804a3dba725c117013e392a80dc5490ad53ce61238f38a03317f43368f84a02f19b47d4440187d21002337c3fd1bae19ba7c5ce170c063e2a80ac03307520e5a7a4cf491e89404e32b86611b8217fc04a825f00b140460b582d2a01f0cf42bc82510c9616ba806c09f01e1402e0288e80959316dc18e8349065d16362bb858c8abb2b3c56441c1838213a42ae5009858e15a2803c35104a9401614a81b4a00714e42558568a0030b247ffc55118f93ff62ef82d51b993fee1128c829ff307d40d84ff78d6a3d0a2adc5750ab53a6674c8e169feb104422f83bf07293fce2cb840e9e3b00840218f1d00b13fc622f8c90859f152c16785709fdf0b3c2a58c7c9fdb165426f4feb8b3e137a34cc2d50bb21a62342c6150d093fa608480829fc7036c0374135826a3f8a772c0271dc916762ce85369fcf045c6f64fe3806e3f8a7f2c037046a022a7f1c235011d3f8624d870c827b0134036405d80ba0ffa022c045027a024a7accf5900ad398609b80cd02f500460088e609fbf04940c04fdd825208bc0434fdb814605240794fd98252021a7ebc29503593f56092837506653f4e0f5818303593f466ec80829f9f07d413c4fcd88fe11c429b4fcb888203447d640eb87d603fc0754fc9821610941f48c529f8f00941c84fc5887e0ed27e1c0431eea064471b4ec580863b127e0c21f01013efe23b84da9f7b0ffc753cea70cf919e633c865b071d3846708807e9f77165426d436f86de07cc13c4f8d9f1a020a33dc3a70cf53c060108fac809f013c7804fb98d4218027dbc1010d410e7601c839c9f6b006c00a80b895c300ec57081b49f670bac07a4f3f876a084c79f466f8cde0ed275dc0430d6e183475d479981f637f21c1c0fd02761e62169c2d307053ec615982a301c5394672881669f5f) (q (ReplayFast.packedGroup 6 0x11045194a3f888228fa533c5f31486084c11390a906e6295a341c247214200a470986830101124e2498a6714b607dc1238e7916de2ec63418e3896df02a40148b6f17622c84040844301a2117c30383f10c5233741ae810702d139e60fb8247170e00a473c845f0726195c84ccdc10d55299e0548ffb213200a485b8e2b0be60344614449394ce091c014849309e60f9404086030cd614245e290a31c19124e70984929cf3089c73c4c09821a0404604450389e6140a854c1f704f1371e0888dc6a14b118467e428f84520a3a767c4c11d9d140e27784f11b1505fe02683a4815302a40bf85030caa42927cfc1f500223b4a281c0a9044e140c7cf850519b93de67188e348a07140c1098f7900520dc40928295215211841c986570cc237042ff850520da296c01d80db03ea397c71a50a9815205fc852cd170a1233f2281c0a9171a05fc2818b92a0db010c7248e37019a075c85281769eb3010c7ac4f7981523de48118b20a0870fa41fd502388ca11846444d91852a364200ac01b002a02ea7d7c5fb0c1e3dd2533c50914cd2dfe0178b7e9f4f0a14143832a9e7707dc8574e6d8c06196403f839101f20efc7364e69805e04f26e3c09f1cd1364683d8fd696ff049c73640a981522a3601789f3840604f2054c0a9044a27cc5468c83044a290c11385091d723a4a546c9f3215a02a24f9c0a9151a27ca1a5c34b20852a360fb8a8d044e153452b4a8d8426371c70949f3815207dc113854d170502a60bf80a913e62a3412b9099092e00a471c85f312de25c431f8cb2951b00a404086051c4617cc1f285090bfa294c1f08e4893e702a40bf8b870a122dfc2328b20815300a45468f3b1b2202a44f94f3b970e2a3605481f702fe13147118b2107ca1c6c266841d08be0efc1148761097e16946e58127151927ce0fb817f005238541c9906d08be408a054c17f005202a479d89f31b2303347158a5a951b06047fe840c932f3f6c4cb49f58c7e38e24f9c03b03ee095c2a68cdd13e627d425783a109e20f941df90a91cee049c60881010db527d60fb8b2107ca117c1df8fa693e7062c24b8029151a27cc4fa8e390c7e36427d3cfaf1f4d3cee0548b86932f049c01d8e87013e265a054c17f005202a40668f3b0102181427985090bfa3924553454d86e2153279dc17f092713cc2848bc4815342ec0fb817f005202a40b9836906ee38541c9845f1e7502a60fb817f005209e413b8e1500520e4c22f803b20da3b240ce84b909260e8c12a835102ee02a400e50bb805242ec76cc45f1db142ee0fb817f005238541c8906d077e3b2425c83a107a53cee4c38029072241b41df8ec91e7642ce24984b88bd7157c2b085eaa157036c85d4e7999ba0fc6114831482ff42cc0bf8e7907e23de61128c83044a32be2828c8887e30df41f88cae996f00bc06d899513263de45f143f180520e2c04086010a0a17cc59083e51c46107485583f11cf632da73cd0b302fe0df40148fcf042608a485e8cdd19fa11841c986610c16021407c810d1cf2111c67c50bd8a0a13cc68a50bb809a38d231fc0430c0218146e085fd0126025431f8056a16b42d40c050b9808601640eb8271048e0252852d0a504e142de2f98b78a16b030c0be465184523d92125c24b0ca1390e2828b8c82ff05fc263c3ab009a390a0bfc4c702fe17cc52144c7898e39f4859c17f14b613cc53244c783ee0df4263821304f1131e0bf84c6a16304dc0be44c783ee131c857c031027b0eac09e44c7a15e00a403a838b01022c841f284f31c46180454983f1098d42be48e8a828a9b08a413c445788ae153425f50ad844a2dda855c075098d05fe1be90a11d264284021817f005238e41f286050c0617f433580572146429a854c3c31af5429e1e18cf882ff05fc1be90a11d27010c10980291c26091c13881d700b2133c7494e1380521aac2678e129e7b19ac1df8f3c88af12fc25e8457091505fe850837d088e00a404086011b8218142fe804300ae033402c81d702fe09dc852c137048e02420bdc13702f518fe05f833f049618fa851c3e1076942865c3909f89e62e42704c1cf039510260148409081e0efc07c8e08a13b04842074f9d852a3e7284dc11b082141b601483931b66117c83650998be6292284bcc6508ca30a284ac4271c45424e08080fb18ad326e0998c9aa1232674672431b86860c6c3274f15824e1032657ccaf1641384607d8e111e29423e0c2801c995f11942308cae9e2b03ec78a508d85920af2845c45f16413f6610b8c8a806f00dc7ec508981420f3a843c3bf1f8d3f6611a8fd8a10b068405b49b78cd640a2070c03101c226da841c3ab1c8542067ff80b68d1f1a3c26a507f826e40f283ec0cd016d41ee00d83daa0f30d242db507789e6314283ac84d1ba941ce09d907187da106a837c6591d0541b61df8fa6a0d702ec00d81b48d130f0c548448f822e3c7a229c4530d12123a834c6591f8d419e27a8d008527141c67e40df81be0a4a832c0030c3603aa831c28b050a02e2830c43b1a69417e0158f6ea02f04bc043484d8cb6405a04ec02f01ae027405a429181be0a444265057a07a2b521e5c3cb0a6d414608c80f4a09b030c15e429385260f6a824cde518d931ce2898c72a07713cc58f50118a0a13cc6a24daf8a02144c6d74e65878631aa0fcc03103f23992727c0fd1c9d) (ReplayFast.packedGroup 6 0x10c16183931f2a195c3308dc10bfe1aac04983dd048e06f419f80bf03ae077c14f82710c763ae427e824c858700a403a818f03223c741ee800f0bfa19b48148d548123084c014809103160a54161834b16e228ec4ad89591f5e180c32c807f072603e422f89ee86970a541098277005204947b2837106563e9c23385950b3e12cc2be8a1f125227bc7e6827904ea02840f4834a896712cc5438d7714ce15340eb85fb1e3a19640818391181a0efc4d044b3824a0a54014852b08be0e4c330865b0bfe19b41da84b30a9b00a453381d707b914ae4f78f6f151d119e0c5821300522a745008a03177a27bc22f8e911f5d0b0e14a818b042609dc01481f7035e117c23b83930cae19846e085ff0586119c4af8a3d12ba3dd2233c1f70a990b0e0fb82770a9a2dca048c213005202442958b8d05860e4c64886570cc237042ff8467096a28ea233c6610bfe195c6e080f9042600a41b8846720da2a1a161c2c3187914ae04880c088cf0dc428c846682f739241da8093019a10740bd42c399fa030422f8371042600a473182c300fe180c33583b509b6165452581911e3a12ce547843915410b0e092845f0182398c53080291912063c0c8862110b604dc71e40c184ee344a048c0c10586024429580290726196c33686610bfe195c6e08213187200a41da841d0a3212d46e283730b2a17b413c84b309b514ae109837104ea091c0148125072619842ff86571b8241b432d866d14b60ed404b841d2161024601483930cc217fc32b8dc1042609dc0488a3d096b010c1ee8f390129024601483930cc217fc32b8dc1042609dc092837120da024454442c380520e4c32d866d14a614641618b8688cf196c33686610bfe084c0148467048e09c40eb83dd14ba40a452f44678cae370401486ab076f3dbc52e43638a560f3a048c371024a196c33686610bfe195c6e0827700520ed420e8a631c92398404842c3971240a45c540c18426117c1db80c112ee136c14e859512f606442338f1d005201fc301866b0586290451c8991146d0b0e12b812506e21b5c36786d5096a1b8c16185d50ad2194c1b1497b805201fc301866b12f630a46188991185525ee1b88a4a92ef09dc014807f0c06260c04d40c1876e117c10984dd018124861da81371ea103067608191031e09dc01480750182298c1f7800e876f117c1098277076e294c14e8b92876f117c5298b6904260a7407c83711f4e09e45c4892102062d6c04f8fdb206e36d204dc97b12ee3ebc527400f8716010c04d80590bf6196400783b707213b0613b8c8a94a709dc5c74a4b805201fc301866b1d82294c524899114953b06014807f0c02370478e81d704e2091c3554b93805201fc301866b08be084c5c784db0b2a2e245c38b93132310e41da498383223c7453146219d8200a41c58075008601642fd85fd0cb2003c3368391076e026c08183f5076a2f8a048c0430122016412381d704e1030664581911a1233fc531804300b217f44c88d0e8137010c02c85fb001e216c4c180c1021e026c3104ec1944e040c52e4973949625cc7d74e7987da050c7c049838086216c02c80e7130509de73c908d04ee00a48508ec119ba041c04286050cb642941c94ec1a14239e43414071805e01b478780709cf309dc1138cdd211a09dc26285051f41254e851827304f20d141bc82d289270e4c1c8845f077e3b02078c13701e109de249827703ea39e44a950b7823238f2857c5630abe12f2249c4930be6320c73c8682a15b180c82a50a986e609e2851c285051206b284dc37321513e0e06b8e8e9cf309dc84d81f51cf23e0a84dcf830a0a3fea22bcdcd08ad3e0e84d90a104ee07d41098fd700520fc422f83930cb619b4330860b0512006c14a8635006232447c180f901f602cc3da80d71f5233e44ca8be3057a0b8c79050a1815230e42798c40a1370894644908d951a09da70ecf451c3a3e0a845c0c701c53bde1c9839108be0efc777c03b04520a54099906a9d27029429b4e7984263bbc07c8497098a0e3472145499b9a15bc2a484109ccf40f47908ef72135384e142908c9bb7117c1c986610bfe2502533c02907e20a547eb845f00360e4c1ed8661019a17fc72446559cce01fa13bce1314b639e46ed86610bfe384c13b84c5071a3bbc32a80f90426089c66e8a6701f63fec72181d700b603347ce8be29cf3384c13b8cfc9c2709dc7098e478a0a2982455c2291155057e04086030cd618046e08e2b0d6e057c1da4e1384ee384a721c03b052a0fc47eb801b030a37d405d4e139c26390c0148fca9c2702a44fac5051879254e84583f0892717cc0548c2484ef09dc52d82770152124c5c38e13005217cc24b825712a625560688e2a92a7254c4aa89f518cd384e1098e131ff531fe32c8eca84ef124c13b8c7f015213cc51f8e2298ff17cc1098e13148509de014827718fe38ac1f28c8f87c2388a63fc2130926384c11382770be6323c749837318fd323e2f98509191d056e33586690cda180c6e085fd1c2e1adc0ad8e4884ef124c0148e790102181c31484f3015242840fb827304ee08a41ab8b75174e041c2208e46a14313cc2f98b7c9cf3084c8568e1383ee09ca5b7c0cd1f39299e0548c388d07110471144938d06296c3418247170e2ec424986830be6320c109822721520dcc66e4683892602a43418a671c46)))) (q (q (ReplayFast.packedGroup 6 0x49c684418f837611540f240e7805238e4301866b07ca38ac1f083b519fd012e007827700962ef454e8d8701370f940148c8f1c55012e529800f04ee012c04d8a890d0628f204dc0291c5638e4302860307ca196c335839301a20f841da9096809709dc0258a8907ca1a2409383e5077e388c20e840a809709dc0148e2b1c72181430183e50bfa196c33583dd0096026c302865b0726117c0eb83bf019a049c05b83bf07c60f5c0738fef0c5e3b22073c4b9097e0e843f9404b805238e4302865b1c560f94301866b04ee012c04dce8307c20ed46bc404b8052181432d83930c0619ac2fe860104ee0e2c03a83dd1b82010c1f083b5196206342f78093026e039c22b400f801e026c0c7804b0332084c0148c9100fe117c3018f9f0cd633f47d48c3c8333041c0fa82791879012e161809b0096003c1108199020e124a0ccc199005201fc30086051b8217f453089a51ee9124e04d818f001e04040868c3d01f2269c4d18be7132e341a161c09b1719063e04d800f0442322204dca8d0426012c0c7800f0442084c025809b033200a4161807f0c06290c4b48fae858708841788213020204345e98c851e4240f41a6901e8137063c5bb404b801e0bc47d0800f04ee00a4161804b020e01fc301905519fd012e13b82130136080c0258c3e8137080c0178b73125624b404d42c3801e124c08382c28927294c13b8029192201fc30086051b8217f453189a9135a3f0a161c00f04ee03e45c78a630442084c13b8029106e30fc4d489ab135e26b40fb902d0585115e81e8c0e869703e47f841ad813e044405940c18cb2124a00ccc6d02062f4200bc3dd08f23a0a007c00f0032005c67181ad01810ca61e18d76835b33f428c8e1d1a0d005e13b8029002e33740d68329042600a41a584b302b200a4567884d013e0e4c22f8f3109b50d2e014838b06962f7c07d867f00fe0efc301866b1f46102a1a5c213207a3c841a6845708be0e4c32d866d076a1074222834b081d115e32784da835b38740148d51035a0ca607c84b2835b00a40d68bfd01f612ca0d6c159207a3c841a680b98882389c1df809d813a055200bc203005e084c1c581ad08ae03e433f8c91077e117c26d8595065215a405c80170a570eac03744578716115c28c852b214e19fa2b4cdcb075612fa295c10919f1115e0148457096742b403f44578052084c28c802f01f604245f2884d013e0e4c1c8845f077e136c07a831f863e02ea0d6c27700520e2c0d680f9026619fc03f86030cd63ea4148c3c31af106b613b8cff04ee00a40d6829100fe180c3358f451a110a4613b81091a1106b61018029071a0e2c0d680fb0cfe324403f83bf08be3e1c14883f10b2e0eac22b41ad82b23ea413b80290cd619641c883bf013a2fa481e8f2105c6055200cc019001e2a3467181ad19f90dbe1f5810307163db433f8601077e186c78b80b484f3036c017804d00d106b661e8213024a036c1b88177030204dc20e83b50cd2370404b824704e9012e017802901b609cc034824700820254736860e8093005c025804906a21ed415e40919ede31b200cc01901222e0a0b0c47707e100660078b8d005e084c101801916da2494491809b81b601a471882788033084c101827b16d1003e014800f0032026c66e8a771746275c4ec815d192201fc78e860303223eba04dc019001e026c67e821302c206b40148c9100fe117c30086050c0637042fe866b1e8a398c25a8a8e835b0574530416184ee00a454e8a01140605840ae818b0965026e5c68019801e084c13b801919ba026c0c5803b03ee0dbc0d6802913c229e44ee815d09673a7c7d7436f83ee00ec5d281ad88ee3d5413981b1068a060c12a409b801e006466e821300522e0c04d81ad192201fc22f86010c0a180c26d8dc10bfa19ac25a8f45076a29d4222834b8b2633a20d6ca5702bb00a40ad815d0769026e66e8277013629e200cc21304ee00a41a581f721360fc422f84770726196c3368019192203e45338a89154a11141da4019805207dc1f8845f07261984305847700760a540d68019003609dc510892d1c2e03e407d836f04f209cc0598b6506ca028c0e5434b84ee02441a58cff14b6084c014838b008612cc648807f0cfe3c7422f8605077e075c26d85fd04f23924193832520f912ce0848cf9042600a46ed829c88cf19842ff8bcc8697084c01481610696119c648807f08be180c14e84db0cd616547a283b5088a2a52233c1090a3229721a5c213033200a40ad8f5f017e0ed41c9815d08be01fc78e829d0c0606444b9416184ee298c04dc21304ee00a40ad83b5017e0e4c0ae807f1e3a180c0c8809a82bb05740b08f588123084c13b8b8f012232445c9845f0539024608485191711003e048800f19c50b0e1c9845f0076124c0d881830695003e048800f0426063c161434b8d5a0da413c42c384ee33920c7c47709b9003e048800f186902fe32b86611b8217fc25a400f812233745c180bf14ae084c014800f0726195c330865b1b8217fc33686ab07ba091c0eb82711f8a3ae2007c1990052003c07c807f1e3a180c0c8896d1f5d003e0cc802900ea0b0c1a5818f03223c7442d800f020604dc71e8bde8697010c014896d193e3ebc301865900fe3db41c88bd507ea248471e42c39dbe33a427e8ea8817f084c13b802904ae32844f08a7913ba) (q (ReplayFast.packedGroup 6 0xaf21a6c03121450d2e2878b5686572c8c07e8ae88653042456442f786fa111c0c040dd8052196406e42c3846242a2148c4890aaa154c7da427789f2143c66342698b3e427212ac5910b3903062938df880e701cc0604201824a0a5419541f3878a028405a4091852a0242073c60f0c2219642fe8e890725024601d8268802f003c00b80e700520204301866b07ca09dc0f9820105223ea4048420183e609dc01480810c0a196c3c490ab058632e20f9c27700520204302865b0f1208041f283bf03e636343418c78840313e467f41f387de2dfc09381f505ed05ee0bd8101021a305a0bdcbfd02063542073c01714a609dc0738a6282bb049c4cb40c1906e339205cc50f19d1012e0f981e90579005e00b80b9001e125c13b80290096030403f86030cd6095467f40c18076084c0fa90a3071a03e40bd9093065208044f18bfd1e4240f41a682eb0a3e14b42418bcb1ff200440c182bd01ae38d2025c01714a6012c06040eb82721a1c07540c184ee298c014807f0c0a17f413b8043179a30fa025c00f092e084c52980b9002e012c13b815d01820ca61948107021a31b2194cc57021235420aeca3d020e29e2060c277002e424c07c80b914a6084c00780c102b908060838c3e82bb33740838c648183010c014815d17a240f409b885b1eb2024c0eb80cd0182183a025c27700520e2c0258201192201fc33f845f0c0a0efc2fe88ab0d11080614a803b04ee00a407c82010a9a17ec32c826987260e4422f83bf20d5080651e81091521012e14a827700520e340998ef71c8619840eb81f30c1617fc1ee807f147a03ec518903d21163e7200bc0b92156003c52980b9002e09dc67f40178052005c7b782771a11005e0938497071a0ebc36b8497071a0ebc13b8a63024e084c00b82770052010c100845f0726195c32d804b1b8219b41be80931f8a04dc674903d0202308a100c1270426125c4f782cf0ebe12943ad4017892e09dc014838d024a05ec72181d7040209a454480171af109a6092827700523bdc33085ff0a9a2a22100c38d092e04940bd829506e209dc014820104d23dbc548426980963b2c4f74201871a125c092817b1eca165c1b8812504ee00a4100845f0726196c025866d1f8a2a92100c29513de3bbc55283bf20b502e605c8277065209a205cc277001e080405c8cff0f12196c336825584ee0ed42208c3e817309dc1008029071630b405c807f0cfe180c1df866b196238741da8cb9083a111464d8cc4817309dc1008c2d001e294c12a80f9021203ec65c8bd9196240f4790834d017230b212ac2551d8a298a12aca4f185a33fc0aec15d1922129c78e420194a6003c100827704aa0ca61108ce484ab095413b802905873dbc658425584ee095407c81271922118c65c42558586036c017827700520bdc11089e313be09546a842f781b600bc4be89791972095613c8f7704aa0602161c27704d23b141108a7884d309dc41b8ca08403003c13b8029071604941b88201005e036c0bb813704d20b0c1b78c910cfe118c1df904717b10b0e014827704d2040c7b78371024a036c65b817684d3036c1618125083a036c017827904aa32e46bc8eed0f11095620e8497071a0e24223879504aa196c33683b51962363c23185670efd09561c88789077e331405a856701921b2c1eb87708403294c007827714c609dc7628c8a82f707d472140dd8726117c26d409b94ae0884521409984e20a9406e408589b60d2c207404b8086195c330865b1b8217fc336817a801f00a4007804b010a026476c809a83ff040c350409b81360f940ff832907ca1a0c73241ff813633f426c859300520204301866b0d063f1463b409b81360f9419480291ede341a04dd027024e398c06d8b7f016e07d40ff8ef918f9026600780291db2021404c800f040200a404086050cb6095404d8e2308662a3a12aca871d0635da100c085001e012c04c802904020954543895518c5095604d8683147508060938e630052020430081bb1dbe124c6bf8cdd1f6e3032042ca8d010903761518254810b021400780dd214e0f9206ec0850132003c04d80dc83df027c08880f481bb00a41db40858132012c0078029010a3b6406e8a5b005238ac0688c3881bb13642c98e230136110421f8a40810b003c0148ed9024e003c025809908ae00a40dd854919ba0214302865b07220efc06e81f703de080417b826904de10441f180cd1c562394473802908ae337404286050cb60e441df86010c86049c2058411083a0bb41f180cd0d5a05b47158355150a28ac2d5814320e10bde0dd812709b6102c17683e31ffe05d417b4085805238e404281011455037606e84b9073e12fa1decef90822163c1de45498096049c76f800f0132124e71183e5005242541f0843f1c562a6a22bc1330b3e409c20844558572095213dc203046209ea1f1cec321010b16014810d1ee60792161c12506e206020f2c5851c8906ee790903d069a398c32784d88133003c04c8b8681bb049c76f81bb01ba15220ddcec3016e3fbc764819984623eea04cd0951715012e007804b151a09dc04c8d86831f036c7bc8f7681332a3413b90951b49012e025800f14a6026413b8a62813300ec0c5827700520e2c03a82571c5638e402180cd0c0218141f285fd0cb60efc1ee8393058a150c0c785ef013202d406883c3187e) (ReplayFast.packedGroup 6 0x3a6c03680c5095a05fa48dcfa51e963bfa037c0330752013403748df83b6078c64448db91be236a30dc2170c35242e2868dae920f14348084903822e253a234c09f08d10f9619e83e491eb08b47df48f3858e24c2478c125208923b609c843707860fac72c8f7b20ca19d2474c09f08d20f3a473ce051bf923967888f5c91c700cc23d81fd073606bc0578d9891c308ac7b1416d807a0f2481e8df702da39da46ec0771b8218640058efe91b70b7467248d788f6386a46ac1fd0279231e026827c918308e47b148a580720e42091c1231dcd228e0918e9c913b00942fe865b1d460f72427c0231f952136746906f0c1d20de01e83908f73377480d8e528ee341fc7ac473d843e3f6239cc0db024a05da385c10d07c51c0e46a8af88dff0d447cb46ef842e087c65c46ed8b8a17242df88a288c3118446046d5844a087c649446188c2118c57d45698ad21842361c09f12c90c7e18f9038873b117c1ce463f84761ee230fc6011b823a3431f44679d06009402184668a6b040c70b40838106182430386411bae149673f84d4863f04cc04f831f1e410f3e04f80df06c60f3c0188e6f0a4a035c74082bc8a4b027c3c88f9d1f650d8e28e8362879f14d429283ce8bf3040c49d45318a6217e444e85c9118d186e1108cc88bf3171c2eb88a48a6317542e985c5114112ce01d900487fb10d43b7877707aa1d921f2c57904a10d56081807e8007010c09c861f00063d62130c70304c21bfa144c0f1012a02a4144809509e614144bf89eb140e00fc0fb88e2851302542798095044a009c04086030cd60ed407880a913d603c4142828b08663e4c4ff4095851202544c642af805e3742144c9ab05120abc1aa8399892e003a1aac9a309f226ca157c8fb01e20236091808c855b08b40fb8477035d0a264d582890daa0abc4e5802501e213f47b789cf1376164c22389bd004a3dbc4dd80f1084e0ed479e8f14851300bc14442a1822a2ea2144c09501e2149429a82850516036c0599063024e0f3a0dac7470e7a0bfc3bc4095935600f41c889a3007a247c1cc8289036a062c47080431ba607842fc8dc1012a091c150869306aa213a150c8e1008606d46e985fd0cda03c41448eb1050a0a2c7c98f85120d0a261c889850a26268a0dac39112ce0ab415081b5051208b410743b3893e12ac3854399807a20da144c289050a12040d9439188ea0e9c1cc4355855a0a8410680f104620dc4138434d88ea1362078c0f1055f14044d9411f806a40d207bc7390e820bfc3aa40f1930a2544078891f023e03dc09c82ab81f63ea4143c66b1ee219a207bc11f0ee203dc47e88dc81ef1dc408f80f71751057e010815e81ef03e4470828705163a6409b80f6823f0aac1aa83911b820d3408f88e9008623d208fc11f05560d341d98117023e0aac1a683b312962374476893d007210ec15082af1e8a19ac720812f1272038c472848287672ea44a188dd011223b449e43918cd20d34155811f0722045c5d443919e8a250a1a6cde50557047c14388f311b63c84483843b1ec2241c04986b70082000446b83e51ede240a08fc11f0556241c075c0eb0cd23d12155c2ab055e03940a6834c86ab00b441b434d86aa04e4298852505120a1c142828b07fa00b436186ef0dda007402080930c1e0ecc1c885a7069a274a1d9ce4100ee10ec07f83eb076613241ff43fd827200d425988e9087603fc1f580eb0c4a19d40b183fd019a2392259c1390d6e37043348fa8801b04e435b860f1c82010c03b843b01fe0fac30f83ff001a13241d94355827200d42988525050e0a1437786ed0722277c2d3834d85fe1bea08fcde5109903c64a88985055a0aac15082af01e2047c1aa891f01f6186c1a68213215a020a1a6c0fb069a259c01384b28c3703ec09c8e9911c103ae6e0861b01d5047e078811f12a1236e09b8287051603dc479411f850e047c7908932823f236c08f891f11e2239c3b888e891cf3d14084866b0cd2180c6e0807f0106000400f802704263bfc04988e712ea06d61448285090206d2478c8d7120e240c7a283e50cd201046e08eff1215236e47888db120e23f60108fca91b73d247af88da91e3249c7af88f091b704fc485411f855a0aac15082af06aa38744cc40f1930a2544143828b04663cb446d891f11fa24cc08f89991e92045c07848fd9e9e3d8c4cc48f59dfe27e2476c43b004a246c7a28fad006a19ac0668659210e418a46dc8db1ec623a47a2866b0cd200d430e8dc1011e03ac08b88dc91cf04fc4f448e5877e418a471c289050a3c9a1a6c1f5069922ae01e801c909f08844c4484d855a0aac15082af06a919560108e1101f6001c32a483785120a2c74a411f823e2ea23b8c04d0ee11fce0908ba88ee300bc6c246d591c6140447646cb816a0b3405d468983c2016a343c45f077e0e6a173c09f05ce4142241c10b090519fe1f18dd90805195e013864c8ca71964048462188be3e422f7c0fb180516ae2cf83c9082116760fb847b07e1164601a839082c307dc0b045698bfa25022a9c22f0f2d1536116848109b5152627c8a9c8a5b164c26d4493a04233e2045c233006a022a244c09f20a1120e2c3840286b30d6472d4457822e02221f2c0331b090f8e013884e87af112c3ac43b799020894581439f99b608846404391845e405a1b7c8f511e60af21aac8fd11f6))) (q (ReplayFast.packedGroup 6 0x3e4057843f08c237b4208855c88c303e407780a701e910fe07c80ef014e03d407c82cd1ffe3a740ce8297015e102c2ae429780960b341d9895083d304040868c148097010407780af059a012c2a8854b0aaa02ac0f48f211bca0a5c36b436b8f7a1f6418187ee852f10340ba832b097e080c071426d88c22caa0f4c04b0aaa02bc13680ad073602ac2a5851d008203bc066828503d20da40b58f7706fa40341b582970dad0dae6da84be852f32242e0802b052e3dbc6cf8a8f176610fc7d6429799ba35dc0828c0c83d302ac05380ad009615542a5851d008203bc166828503d20dac0f6c1ed01c507a6169829704de12fc6f681e8852f021c42341e9829a40340f441ed83da01c2136c297009507a619586d680970b343be837d1d9202ac0ba816b06d2029c056804101de02bc0258e4d18fa08b43b7900d1d3a09b40c181e9036225540e7827284db083470980c1141627f44a3890f0b46040c3c0404b859a31f43be837d1d921dbc07780ab02d6403474e8369014e02b402086910b4a012c135826d0a06384c4fe8947121e040c3d045038306073c76381b080971df41be82cd18fa3b2405580db06d2010405780cd0ede3a7414285031f42232c0258273034e16d43ce48cb9416282427e89f08f3b003c3ce8a7e8d230b3463e877d06fa3b243b780ab1d3a010434885031193003c6784503969a140c5a7477d859a1df4071476f83ee12fc25e81a7119910663bd876f08321bd23bec041059a1df40558c7d1d3a02bc46486911093212467848c9859a232c0fa88c9097a23360e88272919715bc7fe85e3081923260fa90af050a069c03884bf06d615ba195c8c906562b4a464c8c917f6041c5e748c9820203ec62a48a9980a352c0808b2a9123157c2b085e49093003c585477d8efa212242cc477097d212607780ab05a60b3463e8e9d108f0c0436b47ad9016171440747818f02173c2df87fc8f03202c2e987fa8efb0b3463e877d03ea038a3bec2cd0efa15942b1817f01c51df6142836b00e23bca2e0cc051aca04146a54041892e0b3c02044a18fd21f5c18187ba89331264255849f0f5512663d684a1100d05361a3814c8767018403e420d8ac20d247094041876608342e082730932069c6de8040876701042e083b303a30d142b181d11c250e8e2508780808303bc3a483a300821c9a0a6c0f502990c061a38369201a1572020c2cd09321dfc0538955008201843af40418ebe02ac02086e280fb05d40714041859a083424c80ab0efe029c0cf8e9d019a0c044c58b0114ae01f44aa804100ae17ec32c839319b621241b4804e87471704106819d034e0e8c41945c1841a07d4779820d034a1264166828506d236ec3be4499841a03bc05782cd050a211c13781f503d221640ba836902d605c41be8dbb1026030417484990aca14742528497075e170475785a090b3211c10681f51de521261d480e2908f212422f820d108e06741d1c7f107462542423c20d0076083422f81b10306211c42c82d3056a254a42cc45f050a0de42b187f08b831e1442c87490eee1e1c18285c119d121663cd87c50fbe0c0c67048498ebe12a4382484786d2117c3f888438ac612763fa8e128627036c1d7420d859a31f428e80ab0b123fbc17780ef050a2594709837906922164106896d0626127444887ff1192232c46683010b7a33a224ec8430efd0c4e1898ce9108e12747f048478f0212a442385bd109108361668fef05de125c106896900ce229e24c88a9093e229a24cc4990eb921661668fef05de125c4b9826f041a019c42c4969859a083402f896892e70b347f782ef0fe225b641983a312d3116c4a84965815a0b341778fef014e24cc3fa87f0908b201c24e87ac8627211418183130f4a12a43ef4845908a0c043d784a910152116449849d105d210e25187089083200c3ee83030f811fd60e681d281df0b341a180ef12ca31f23f8c841108a210c464404f859a0a1402789508f3b38a400b8baa83a7074c4a844ed87f20fdc3b2445389e63672175c53d099a13b422940ef859a0d0c17580c101561e743c980ef015a402a3d0c9fd121e28144ed82270b0e1f1a3cec3431c7a1e4a3cdc79b0f3a1fc420c87fc8f3b105c20a87f48f371e743cd84130f41259e0108e2092cb147c175495f92ba1b741f986d892bb1b943b583f50ef1256e4ad8d2909e6347a4adc50d09ea35824acc7bf0f8e0fcc3de49559d8e0bba0e3c2cd050a0af40e1c1c703862546056902a9267071c499415b8042056a472c02111c91a0609f83e90876183c340904f012d253e7b7894b8002246a493c1e1124d24860a18920928704fc7ac493d804a3b5c71c493b8ad637742a284d8927304fc79943a18dc20e8436b493383860072498c45900390e861d086da925b10ec7a08f4490ff1e246cd482588b20622346c87f05e6227a292ce410d1a149233cc3c30cf2100a40cc81909d62092421c4a1108524ae09f813918352106255849f094a210235ec6950d7924a615882a3040d249e0a1885a924b0894710492381fe395a490c4271e99247e07d86a10c021e62456c64707c921b61a3838090d30d540818fb885070f742fd86590505219e2bb858b102f22b470c481585963ffa409c28505960af2036c06d10ce205420c886c80db01b44098413102d01b620a841710d100ce02683a90066) (q (ReplayFast.packedGroup 6 0x402a025c04b092e0b3c02580a700820504036419b8f4e12843e687bb04b233220a0c497059a08246f9806300be066a09ec13d108a200209ec13d0f52126c3d5413d894612a43ff406d8096125c055813d09321254025806d092e083402080af059a20cc0ce8e5302820ecc135419d827a02ac0258833093202bc17e806d0096125c1068041059a05041d9848712a105062f28313070901b6020806c80970b3402585510282177c2b741418082012c036c14100da02ac09e80af0dba0f7c36c414182ea17841c2406d827a02ac371406188161b62025c04b041a0504020806101b617941c24061815602bc09e806d059a038c1b6841280970b3402580ab027a01b415a82850a963fbc0ce856f06f6038c4a880610dad050602580ab027a01b41a38253041a01040778175070a16ec2f186d3059a02bc19a8f35033e07043ee879f100a1fac400841702821ea40d0892900ce1f9a0a0c57704fe15640de82c720121a6c32386b50bee156c0a082e083830b3405783351e6a067c05786e707761aec34581c10741067e3f0880f0faa1fbc401880b0af2150c27585af0d761a7c80487af01c6019c3f4404b87b202ac09e8253041a0104077819f08be0c0c20c84b1009605d41c284db0b760dac3e384cf19a90dae1b584d311b62c721b5c7c909d60eec26686bd0a2d012e057836b08be103402584ed07e6333a276c7c715fe136c46d44b181de094c09e83d9015601040cf83030832096c09e80ab0da110fe37286e70b7a1b8a181ccc908be1b4460984db19c9067e1ec80ab027a094c106804101de067c66483031fde12c40d2843f0f66097c3d144b18fa2096c3e04303999202bc16686df05de0694181843f9826339423b8ce286071f1c3de87c90f6e1f143d1853f0b7a22b434d9008833f02ac09e806d01de02bc420836b033e05d41b6804b1d920f7c181419f859a0bbc0cf843e88c312c4167443f81de04f405582cd01c6254403084a086071f7c40583030f8910663e587d506061eca20bc53b0a7e202a20ac4ab2011104e36c8ec91f55102e1ef86e287b302ac6f6404b8fb6012c3fd436f8dbe1b8c25486ce85a710942108c46827b01b41a380ef01f2403409e817506de01b407c8e031f6104f607c806d068e03bc09e900d05a60dbe1b7837986f203f40808adc86f32b140838bc886df2c045ef80fb18690d262138c6885d30ba41fa83f711690ba645883f911890b4e07c8dec82f703e4276895c827b03bc106806d068e0db40bd8ec9015e04f210ec3df0f0904f607c900d027a37b410e413d827a36dc291852f0b460b4c3a387650dea1de407483f9060a2fe2169c2d3082e1e1c1ef876c85a71bc4137c3df0df104f620c813d0dfa104c379421d95a233820bdc0f9015e102a09ec415082e1dca036c2cd00820dfc70980ef02d605c480681750abe15941c0820d015e04f4036817b1bca10342c989010482236c1ec417b81b637c40bd406d926a0404082826f133615946f2840d0b26245447f8241043a01b2137c90d1bca27ea09ec5650279094e020825284d70b3463e89510a4206220eac16b068e05420a6c345039e384a09ec79b133d013e0b5814c80970c0c3df4041859a075405782ef1ca602b40558ded00960104027837d01c6019c09e8848809f0b340ea80af05de394c2c48fef015a02ac6f6804f0096010413582e904de0b4c1b48fb100ce04f4195cd71001e2d42169c04f015607547f7858904d60ba41378645059a31f429180af05de394c6f6804105a605d46db879b1696003c6b642e9859a075463e851f06920ba2137c5cb0f5909ae0ea8fef0156013c37141d5809e02ac0ea8ec904de09ac371426f8156013c05786d884d70f7c135804f01561b72135c1d51d920b3402780ab009605d403e83b300ce09ac4a841d5859a013c05580a7015a012c1be80e300ce01840ea801d04d702b4057819d0306254c2b286da83ab0a142af82cf09620de4257818303ee09ac0ea41c79572003c5d5404f88c209bc07c8297009e09bc020832b06d202b405381c713b6251c080890e838f0b3470981c71c1209ca0f4c1e915a62c8c0828b3c83d307a46714297815a021a0fbc183036105ee1b7817b0bf227520bdc10d02022512027c1f701f2012c07782cd087e1554177819f096211dc23d804f056a149c2b082970a06169c2f2864505a6403474e836f0a3a02a40bd451d93a204344f3436f85720ad4484836f020a2402281c2cd03ee10fc177819f0aaa013c14b8527014e11dc07c804b015e10342d0837d0a063b1a027c2cd03ee10fc177819f009d0c0607f8b5e809f09bc1398345009d07de13780f901de02bc166828503ee20541018c7d00fa02b428e840d010e0c046da443f84de0a144c3843f09723fbc73a8ec903060de221fc8cd04df03e402580af059a09bc21f817506d23cd434885a5081a382c1898ffd130e1702348c36900960b3474e808918fa3fbc28e83130b8342cc70945a5859a3cd40778041087e0da40b5837d0b4a09bc76485c10efa1a4408289090ede2cf2348c2cd15a61a441b7477d80822404591876f9c261a463fa84b88b8310fc077816b0b4a036c10980cd0b8204340818a29004238ac5af45c1887e03bc0b585a501b6084c06685c1020228b40108e2b16c1170653a80211c562e822d2c0f92019140e03080e2887f) (ReplayFast.packedGroup 6 0x5ac3f741cb84c623cc2688807101a139c28b41c98f8a23cc3e3419f8d52191c166804105e20c9418c83230642019405785bb0bb6070c0cf82cd00820c8c0a686d683871edc3f087e30fb21f7c2688575082e162c357869f11e61e940a687d6833f0f943d841838672094203ec26309560b1c0b5869b0d4618e431b818310e2074444981bf03ce014c03e418384c613ac0de834104990396020832505e20cf42bc819f0bba16bc07281d510320744273882282d714ec20a41418af2191c0cf85dd028220820a6c06700f903d607a804106e605d41908323059a038c14a81c100da03a20a0c0e503a903d602080a7015a176c057806506420c6419282f1059a070c393871d00a20f542b2871e80cb0064230806481d32c1c66782171909021e08f903f091501c60a08b2880a30d140a681ca809f087c6674019815e0062025c03103050066056804106420c8c04380f500a20e6c14a801902d60c94025804f00e205d4077407195d62b8c2328ada809f05ac00c8041052a0144056839b06420c8c043804b009e03d419282cd050a056407780e906ce178c0f58e1301c609b403881c9114d03a61668041064a0c64191832102d6014400c8295015a0e6c07a80870096013c0ac8285091203a41b281ec81d303a45788acb165a2cc458980ff0432160c3e340e98dae03fc56a84651585013e48a88f908ca2412025c041064a0c8c07a804b02ea02b4190808700a20e6c05380190632013c806821d15c62b041e187eb103a03a4443421d8ece0f0c5658ab301fe04e43cf41918b520864577406d805a021a00cc05100820c94191832101ea06440368175038205ac18c80a7052a013c80686d702120ca4112801883231ca436883f90e3903d6028875b00820c9419080510e36087407a406d80da0104190820d00820c8c19280ef032108762698760832301b40288041064a1d643b080f509a609fc3bf40f5838205ac684406d80a201962a5855f00820b3414282cf0ade0dd41b380e31c2607c40384051838205ac020832106460c6419282f1059a01442a5856f059e16ec1b985e30bb212bc0568295010e01940ce821d0e461ca438b872b0e4a14f419e84e71165019604380ef160d0146032805103820104190826b041901961298051038205ac020832106460c94137825901ea019c032806d010e0b7c5a18b17167e0dc42698ae7052a110c57a8191107d0b7e0e0816b00820a5464282251a1103d60e0816b00820c8419182cd01c602b414a8371010e325c69c8225162d01b6020832302d601441378067014e0a5418c804f01ea0c94036877504ff0f7c3b3426f838209ae0ba845084b30104191832501dd012e174804a84a707040b5804106420c8c192825902ea02b414a808704a508764ac826b043a21aa135c3f907ee2172129c20d01de094a12cc051038205ac020832106460c940568295010e096413582538dde094a135c45101dd0966228820c80a30104166837501c6019c0284253967e086457a421d87ea218a106c7210e4e0f7c38e41f782720a1a028c04106ea0d9c020832103ee0a5442187f119120c8c056808703820c64244805083ef12e44c3849c83d712fc6dd84b683a70edc679406d8f0a1c343bf806d09a606445ec41c383861c4c19c871683871c4c39487270e5613ac29c85bf116507060208325064602bc20841ab842e42520cec73d0b51061e1428e131cde061c00e419b82ea3bca0c1c1eb03ed05ee14a818912a10146028810f9c02043c5698109179d043e0878e0082d70104190832509b505062f78c5c821f03fc0818ae881df05ec4af406d8dc61d2407486f880a31b3c36f81910da1012e40187eb07e61fda020c04b03860b3402580411ffe060c05680a700a20072030cbf1020a040469a8de51631010603082cd0082012c158837f02e205ac0ba80ef015e10340368fef0d3240340878141033a05ec0cd419d8306073c4a8419b83360c145fc80e90dd6097c374419b8e02097c3964141859a010402582b106fe060c0b88175015e103415c80ef19920c144a8814d02f61d3439684eb1a75043e166804100960ac41bf80ef02d605c40ba80af081a01843a5810f12ba0502087c04b00da3fbc0c1810f0e1d05060cd80e90df5043e05380ad00960ae400e825f029a1cd2036c06d021e03bc3a482cd0082012c158837f02ea03bc1ef8746821f01b4166804100960ac41bf817500c20e042dd816b033a0fe429f830502821acc311810e833f0cec16f410f82b2043c074826f0de90676166804100960ac41bf81750ef20874036419ba01a2fba036c0af0ed60b34020804b05620dfc0b88175015e10343b28061059a010402582b106fe05c40b580ef015e0fdc036881f111603a4182900d17f101b603083f7059a010402582b1070216ec1bf816b01de02bc29c806d0336128c0ce83051992078c06d8a74833b02bc3fa8888833716ec1fb853920121a74331874502830c142c6406d902220b419d80e9060a15dc40b858c80c301b4020804b059a0ac41bf817102ea02bc03086dc80db01b4166804100960ac41c0837f02e206e415c80ef1fde1a642ef818b03060b3c0a08951029a066c23086e50da61b9c36f82eb0dc1066e25d8f35033505060c181d280db125c167806d059a010402582b106fe05c41b7406d859a012c17781ab014e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2e27c800e834b0b2c0d282ee85d320d46ef883281c70c2c07142e186ea17b2160c1090581094e09f825285530aa415a838081c7150407185f50b150b7e0148f22842b339438182151f35083e6668249170d063e15382b7041d019e033818e851b1454146422f825a08ba16bc2311fd90b56014839285a711b422e42d188f619ea077c54501dd0b36010861e85930eb447142a181fe23b2148c45905210576150815c858f042c21e42bf82862f22152c2a51bcd038e15f80e2858304fc77d42b980423832158cf6f16850abe2808db0852f078c0c1428d8a1213f46a340a5814a3bf2145c0b7211202ca144c47716150a1608581e4814b0a2c0528fcc84ff0fa413f42838a1e336213fc4231f7903be2ef80ee84df1c14255875e84db33a410d8cd881cb0b5c072426b86ae099413041f9846a40fa06fc1f90036037a06ac0d50031096601382210101094e1f4807708761a047c484e509c6025c342841a837b0cdc0de82c11e15094630683dc833b06440ce8b0c832306740c841c58b2a0a5411b8fd481cb0714072422f888e3fca10ec7790eee17343a8400b9b82130430c800b1b9d08367e08dc31b9d081e335821301b907b615382a302a907ae01e83c9063d06ce16482d10365079e11b84b283ab0fa42c18eea83a3076c0118182823b0474117903e839b0ac4151820e839700a42cf8feb09b2084c76c41c99c8218cc1ff41c38466023a0e0cf6f1f0a00047a841bf88420fa433741b9809a14aa0cfc043004a404a0c3c21f030e30fa0cdc0a1007604cc14a83c50175061e0c38217184a11dc61e85131871061e10d8213186a13842ca8c43187213f4620406b80d605520c1c04307ba18346e7417b886638820b5c011035e02ac71a415383c20a0a0a6c2331ec505061128e3881eb120426e40f18052040c1f58f7a81df0b542b640e586a24132071c54106160a32057c3b907a102b62bd84de814f00b44f94087877e0e7203ec4c10ccd01b62c3867880cb2614032899301e237bc47d4067850a0a2c15740658512264a028c73f05e61d2a00cc019059a038c020c04106420c8c14b804106e20704028806506420c8c19280af052a019a00cc0db00820a5400c406398960b4c6244019815e014402080191936018c1b9806506420c8c192806781de03a4106406380820c84191806c8033010414a8018803b00a470a839480330b3400c80a7015a018c0328041050a019c1b2808700fa12f48578e131cde073400e407d810e01041668325064200642aa80ad014e019c1d6807d01c9021e02082cd0032029c056806706421554192807d09be121203ec3650a52061a033c387009a0ac403e4063803215540208321064a06940318067015e0e5c04380e589be122a043c04106460c9402880af081a019429983d107f901f6412801c80a301440ba844e80bf16f4388405182ea02bc032804106420c642dd83730bb603d40c1805107f2017c03e8563010e209c432886110a6217c479833d09ce3fdc34d408787f20c6417884d101ca0504244893680fb017c07a818300a20fe42ed804106ce0dcc2dd8175015e0194190831905e2384c0dc819b00a6021c26880e5028201f4416888b11e60b1c255815280fb053429c88bd00fa177445b864903a21ae41dd8872829b15dc2c588670d5e0cf434f88bd11e620f20a0c0ff02062b7c08f8c4e81cb098c12d883d105a20a40e8900f09ce20e2043c82710ca218442988f3058e12ac2ba8539067a1a6c351869d0d6a18dc33185af03ce13d42c5405f82ea0b3407182cd00820d9c1428dbb01ea060c02883f9015e1da402083230642029c05682cd029a0d9c07a818300a2176c2dd8175015e0c64178805f1266384a02fc06d07f2017c3b6888300fb0cf427385dd0c963d0a02fc0ff020623da028c04106ce0dcc0578019064a0b34028807d1076069405680a71266384c103852900be05ea03ec04105e20c940ba80af0306014418c888d0bb622fc0a0863100ca22ec190886306ce0b3413182c70956038c02981e7037206fc7098563117101462ed80410b7601941908319064a0b340288855112a225c043807d105d021e020832506320144166814d110901462ed804106ce0dcc0328325010e234c0288e130aca0f54461405185720104192832110de0b3405680a70fea24cc02888d1109621dc274826319ad021e0c180f50bb601041b385bb02ea0064190832305e20cf42bc80e50d3605ac2d786b90c92177407f8103010e067c70940878aaa14a447b8295010d067e0ba82cd0572038c0208295014e02b41b38175003215541908323059a061c0438aec82d70194020832509d6139c0cf816b10ea0744467419f80820c941668783050a07446dd882a81cb191c35a80e483070b3402082f1064a0c64191832100ca02bc2dd85db0386060c3e287c70f9214e42bb833d033e1a6c35a85af0776139c3d981d10f85067e3e284150f4605343dd4183833e0b3402082f1064a0c64191832100ca02bc2dd85db0386072440781830d3607543d7814d0fd1060e2bc833d0c8e1ad40c185af0faa139c0e88808839315dc268858b082e14e43f6419f859a0104178832506320c8c1908065015e16ec2ed81c30d5e1aa4358869f0c8e1a540cf81d7039207542bb88f303061f4c0e884990395075602085bb015e019419183251016) (q (ReplayFast.packedGroup 6 0x112425e405f89ee144469940518a2a0a0c27e8d44803337ac271805100be013426f822d01c210d42248381058a0acc1a18019034206d200cc03100d200640da405f89c601442b984df045a37a40c7805f0829063e83c8d17097a126421f816f1d0e07a202fc4df045a01442718de9054a093c2b990790902069c0d4849500be0ebc41a87310eba13a46d8405f897a017c24c843f02ea0e8c0d681e880a301442af8561050227dc50584f9141d014626c84df00a2038c029822d049e05640d184350892087439987510e0e12ac1b040e39bba1362028c4df045a138c07181a1039a063c162805105fe1e4a071c4df045a0c7407184e7082a33641578d8a81c7062c262852901c616dc2d982a30a3e15b2294d01b1d5d038e6ff80e2863b137c11684e30316131424081a7058a014418e80e3875e038a24cc1730931138e11b84de897b12f43bd85c50eed0f961f2875e8663241c19843df84420f7a1e5c7f307950ba624b82e886bf0d7c605440b88163bd225dcddd09c509762e884ba802307f4008400b80ee002a0dec25d03790646262819080fb01dc03e452788920d3a292c25f0e5d148e2eb85c70ead14867648dcd03f606ba28ec1770a8e05f228bc10d1f790b6e0188dff0d2e3c3416d8068893f1d7c24f875c8a073c3407040e38ec21cec3b1874f0aea170c07144ed805225aa06cc4e119b1010606c80410c6a36fa273c4e70ba217543c244e78ea6172c3aa44e39bfe1e540d744e18e42096c39944d39ab2108c6ad443989a6108c21c8d2c89a734d42168d2a89a30b3c2f3406380c610bc8304499897a12621a7c751065b17243bd411386e20cb41a7857f022512f62e985c70f0d12ae3bb84ab0e0d044e1b88112893312643bc44a78086039c7cc42f5894e17542e4878685e70bd417944bb8b7e173c450417982f221b40c0405f8e1e017c386430b84da2c42183c7610ebe16f43b142ff8076027c8058dc685f712ec66e42f585fe0bec17a42ff8e6e0c1c3a042f985f21a3444742f985f20c2c17f888085f321e417c887a894f1d4c2e28756882b105425584a70efd0b1625e8cdc81ef2cd41628d5c80a303dc02882f906161cda236cd37163634942368b9a899b114466e44bd999212ee28a8ce888a330242288b328833106459a44b98ff217143fe44b78d4a179c22442818dda0a02259c09f007623a405d4311875e1c6c39d831105f61d84327874287eb0fd481444b18086246a0a3c233095105160a381448643041419044af88960d243ac44a9806a045c04744a3826e3a1a179c7150e2e0bcc38c40e7804a039a229c13f020e114a250c0211edd127671086690cda084c6e085fd0969126e021893d094e1a4a24cc5cb0eed0f060f0802320320f72160c1050d41077e02182c0831b010c6e94147828610847a641458716008c0218077084240a47a6866b0cda05140a386590bfa3f1c1c983dd0782077c0ec818d0be1123e10b868287f30fe466e448b8c4e189430e8dc11f1d12260178e32890b0b0c3c785e688f30884710447392961242162cd771b160b146bf43f984420fe205cc0b91db511b65f98d3d02063ee47b640b9844202e2235c61b192e086c64f44618286070222ecf6f16790a0e2898282818b03140378209054e0f420bdc22102f50fd63358e4107e90fe608682de8227044c7ab42df88c60b7a1edc3f9022a0f6c26c43cfa08e0444743814b079d11660178f8288a710c478c4451820a2b320e4c1c90c4d08ee11d8fea857f04fc15f43db8b32163c7498f30803708dc1ed801b0965111604f81111da910f61aa8f5b179110660078d5c874712ac1d14417886e03443c544158e121294386440d94b6237c69781e119290e76282845286630e746a142e5813e095c032803f04520a54206908f08e63da213aca57021a2972072c17d0302039413a428b8b360a2a12ac2550a6e0af41728330882708a472140159bea00521edc295024a0f6a008c47b00210ff611483fc881b0b9c35f899c881704240838d5283cf04940f3829501b641ea204c21b19bd0f2e0cd899d05ce0f2a1ffc1370272415a1fecfd702660a5400a43f9846e0a721fbc50f16a90fd6210904287e7108471043e58b8a1d8a1efc10d19090f665e084fd177d0f567b78b3a8777049c76f43b99ede2ad2074cf6f01d10ede65e8fbb193d0ece08681e4874319ac33686030bfa38e41318e3682a700940a9439d8a0a13e46a34323864640a21cbc25f07b90e561118722870f374c65d437f81b64214819437b877e240a18ac23706290c06180875086df045c5f5436d825e07e21b5d03d15ad0d9e1c2889906030c0466c835d19910d965d68ee3177d0d7e222842f1b590d5e1118587021614921a8c3c705ce11aa1a3c4f31a150d161df8482867b3cb4581430186b60d7a164c10b0601004600882c88677109c71043398cb20b5219bc1f5045a11dc7aa82730096372219ac0f9039105ae0fa816a80bb161c219805c8653143463943259b823afa191c6a10cd1017602e83b486430f0c2198f7a863f00840bd43198a1a140463c43138a0230ca182c10d18a50c0e04f88aa847b0b4c11e42fd883a164c72a42f18b260216042821308110a660a181031df5030e09880c31ec5032e23c8dd48187027c01a848f01e611a40aa81ed0186032c2ab80b3853202ca175d0531ccd) (ReplayFast.packedGroup 6 0xed4617866b066a3b9a030cbad165e359c6308d29027e3cb454086b70c2618a4163811f1a99007e00f842d008216ec27e809900c22e7c6288051027e247c7a68bf714e60eac026827d191a048c07b8cc88247113c134406180c2026207bc4531c0a0962077c453020e239a04cc4fd0a1e007c0208c61175a34a46b7813f0a32353422981070c4e3a643018a8107c624fc654401f89fa01042dd844d085a143c04c801f01de00a40078d3b0c9a3142077c40b18c22eb46a68d6708a6038e33b81e4803f007c0078d3b18a2042408c86dc803f31845d68d291ace35bc09f81091d322a04101864d0002007c78480cd0371026604c806117ee2e7c48f8c50813331845d68c0701d6359a02fc4fd1a21010604c84ff0082017c66640999a02017e6f78041013201042dd84c5012a006402f84fd191a14546948b1f0396186c84a409989fa14546a0405f808216ec26280950032017c27e809900561454050cf6f1a75026628a8c9c80bf010427e85151a510106046805f160a017c02080a1161213f42168abd1232038c04c8a1681c73d34070c13702860daa050c50f09fa2d3a04cc20301b6049c0338e0f1d0a05dc0e7900680bf02641cc85bb04ae019400c804100be146466e80990142038427b841881c308845d78d891d8a2a2c16f81011822036c0dd8291009a1222050c5bb04ae019400c805f19050266675805f8256125c0078cef008214642dd825700ca0064216805f09fa009c23c8d4c80c3143c007405f89fa32a2020c099160a026402f85bb04ae019400c80611ab635d4656804104f6337421a8585021a0f0c33f4041813216ec12b8065003201846568d751ab635fc02083f880c30264030804119ba33e401480a080c302642dd825700ca00646ac8ca30082018466e40998b76095c0328019013213f45978afd20be2d0204cc5bb04ae019400c8041013213f46b590311b2d026627e80992062354c65d8221212902666b38ca91a9a018612c8dd90765010602f85bb04f6010202fc061160a02641cc805e81b33e643428e7881ab01d46e0861909ca1aaa04ccceb00c3017c24b85bb04ae019400c8061013213f44d880d4813313f404c40d5801e2af450b8917168205145a44099801e2bf2030c4fd19e9017e12b80650b76010400c812b19ba018404c805f14b50286086858504fd02666ac8b2709a6356c2c283e9022a145a030c0f71912088459a405f9906054c5c340418082017c1b8857b02e1017e1b882310132010618b80508033048c00c8061006201040fe83ab0372372c42c40418082017c00c80a10b3e0c2c0308eb5034d028602f804100c202841858eb5006223540d340a1849e08dc66c84350892138202fc0610062010400c857b00be036c050858f0b3e166409381f301aa14dc7e6818509ba0dfc2028e7b036605e206ac2a905e9028600c80610342017e02f80a103fa37347648502814337ec16d405f806211dc26b82d90d2e37fc070405180a2017c67e40618082006406a859f1d7a018466c830b1a0614040b9406181aa00ec00c85990b3e163c020824f0af6018406c80a102de0bd206ccebd0b3203640ba406181aa00ec00c85990b3e163c020806101c6028605082a905a614da071c0190082035403084770af60bd4071852080c3167c6648ebd0076049c2cc858f0af605d4077831b01420aa46f481b51e423f3426e841500c222a41098d2f212a2c6a0bac56b05e905ce5ab8dad212a35ca0b7c06903f63732071c0190af6010417a855f08ee03542cf823d07b6148c1a784071b9a38b428e40d981de0ebc1f240d58082006406a80d9046e0b44071857b031e16042a285a30afa07bc0ba8ffd0af6145421c852681b30354020824f003211dc2bd8449086a148425e80d881ab010400c857b01aa084c11b84d702de14a422484bd086a1dd43bb84a51a2d05be2bd80e3034603bc18d8de9097a10540b9816f201a11b417d805101ed068e49d82f481ab03d402080190af6038c0d184bb05e9028609381f301420f1406a80ba8083010423b822d09b905d666e8451160a045467c8bc71f7a108c67d4115804200a453e4041845a137400c803b02ea3af40f4822d022a03bc020832b075e09bc256849e822b00640ba81150b3e3af40f48ce9045a0264195821d034a0bca10ec22d1f9e3af413883af05d107a611684dd003207a4077836902ea167c116803b008204ac66e821d1c0e0c4210ec419075e09ba020c36903ea010422a827283d30064116857b01320bd208ac59f0b1e0bb43278115056a02920bac175039b08b407a417582ea08b426e81cd1a0501061b483770081073622f832b09f22d5c6d68da309da35ca0d1c44901de12f20bac019034605d20dac6e30b8a1b9a0d4c4b90ba6171c40641a381de06862bd818e82eb00642bd822d02e202666fd80990d2d05c622485308257143c27e8b4f001e35ba00cc01908ee1362071ccd91a0614045ab8da31ae61284553406984c209ac2924019803201a40958ee680d301a424084d880d3038c0d09079003215cc26f821300d206a40d34069809a00c40d1806902e205d420741a3834613620d4c3af060d038e07181a109be084c0d3cd0305062d446d490951ae1038e0d080e3050202b426c845f0426014402f8289164235720d0c22d09bd038672f80e0808307d40208e8e831f))) (q (ReplayFast.packedGroup 6 0xb74223824101d9038e57f81231992038c09ac4f31a75048e58a82dd199234ac1f4841f031d002e003810f00163332071c2dd07d210840c7400b95fe0b7484a40078246001c679850d001501a622383751cf5002e0918ceb000f06845c78007001606540d0810f14c6010c48d8c3e8017068468d800b00d20684003844714c6067c7e383bf1ecd01a6087800b032a06840038069154a2d5402183a110a101a6223806901c63394096859706ea22442f4818102fa0d4c0ae8f9681c704d401280e3122a109c7a6814302ba2b5209aca1504364252034c447026a165c84e8068826b085412280ed884e1c82071c04304360204349860104be4262003c1a1171e001c0a6810f001606540d0800701da0554213813519ca30fc09f80e301862fa20aac4270a260ca45a6891f0d06389c60e821b077e4242076c1451b5d001e087800b032a06840aa8157084e140418c813f076a246c3358669000e030c30e864301da30820abc5010632330c2478b5281db0fb40719073201e03b20aace6b0a02330c0d58b5282a3286c09d8a1880d304b4223837502fa42d40c081570dfe24a403440fd824240f4234905d1f39038e1f680fd01c504a60fe81b881c7122c727409d83da11a40aa82bb08b101ae0178e3d08d201aa01bce3d08d20272005c123001633cc0058d09006e043c071800b025205445b98f6f078600a40df8abb02163f946724151806e043c071800b129e30fa094c0e3001604a482f8b7a825300dc08780e30016417c4a78c2c806f043c071800b006e40a433586591d06298a01bc10f01c6002c091815102de00dc672814d02520f0c0df83cf020a2d92094c03719ca144c09483cf183905be08780e30016417c5bd905f038204dc0a18e8717b10546071800b02a20134018851302de07f41d58fe282df40c45a641518016038c82f903115f504a616081050cea40ba071ccff001714340918ceb19f22e1c08783e90016296c680838b01c63a32005c12319d633e4005810f02522e1c1f48c391a020e2c07189388253069c0a88cdd0252380a0a8c04d2106141c644811587863cdc32e81748017143408a8123021e06a467581730716054471786010c0a181c32d8dd702ee0fa40d9816f00160f0c0b841b387160fa40b7800b03fe32cc608904b1e6d06a608a81a7809a0a6c149411582462c1467581151f82181432d8cf91d06296a091c0ad024637940918195034e0e9c6f784ae834f048c0d081950352144c1948d9b153a3d14068866d0ce217f4315805b04ca069c0db80f9021607e467241a99bde048e091878d0351048e09181a9032a06840878b0d11ae14046618da1004e085c1f941a9921606520d2c02103bd048e0ca8501034206945a981950342048c5488bb500860e841da41238a022a8c28081231785069e46f81dd153906960ca8427021d068e361903c834314340ca4179888e04b41ba8179091a18ba0cad06719fd063e0868fd1060905e6223859705c105de27a8d7a82eb0fa420f858707f505ce27a8b3682e3319c5708d7a82df01d45bc8baf1d9e3b920a8c219043e2bca087c10f19a105361d588c6828b00c40fe812b81b606e2091c04307423e12087ccfb0a1a343a071c61500f902b670d8033202902666178cbb02122bf202fc05f003e16ec41b805080bf16ec00f80ad0256113c091805f085a043c27e8ecd097a16ec2c084751dc6125c2168ec91ffa372c26e82ad042608cc04c80e3164a2d0450b835d082d043e2dd801f0246113c087412b89fa143c68a40ad89fa02b207bc48105dd02b6287801f01ee017c056801e824715ec1a640ad8a1e20dc05640999dc6259c53d8a9314a20fa40868098821f1dec2df877881ef3b3468a40ad9d6210b46ab8b4f1b3a161475983e9021a3ef40108a9e80bf146400f855301ee16ec2268231015a10b419680f70b76113400f8231015a017c28784fd01c620dc2dd8b4f1b3a04243dc81190351017e07b85bb089a13f400f805f0b7608c40568123106e143c2dd810f0ae606a419384de824713f42dd8231015a10b4298825d10ae227c2cd856b1b9a3b2423a82a705460a3c43d889b02a2065440d813b17b503de27e81590a32017e00f850f00be038e41b8c7480bf16ec216844900bd02660138fbc80bf16ec11880ad06e20d3a00fc01f19f6017c00fc01f013204ac680409981ee053400f809901ee038c28c8cdd160a03bc5c340f7813210c400f80410b7611340918cdd06ba03dc1c281450b0a227c2bd88a10b5a34020a2cd7b09fe34aa07bc08b01ed04ae27f8ccc8247047c07bc0e30132007c2498b0481c7007c67540998082007c61c4061805238bc6fe821301f23fd426d401f8a2a018400f842d008213f404c8b1f0b7608ec1c28c51089e16ec1804099829a143c27e8b4f157a10b404c813f1e9a285c1018519164a0d747a68a17005e06e40668e511f5102660a68aec80c3010400f84fd00c2026469d8b1f173e314409f811f01c6332204cc4fd085a16ec04c84fd085a03dc09581231e5a2d0455e8b25027e038e08580e3058d04ae21683b50cd619a47208dc1204a2edc1428ba6824710b453d8a171526288c1ae810b04660fa409f81c902c903de09180f71e5a2d044a78abc82470ed43348dc1204a047c55e40f7823e285a04cc9b115da31bc4b08b751e5a08cc1f48d1d028a) (q (ReplayFast.packedGroup 6 0x4161f488dc80bb041402e413b8a0a33c2087cb0314b204ec087839f063d04ee52c8cf51ebe04ac61b823100420dc45c281359f0a19a43368dc10bfa42e2095c4f319e5043e0878b0314b2336c091c10d1f15048627c8cf0821f0194581810f1ebe2962087cb03186e08a41b88201021e29647c2866b0c0614d45f0410f87de00ec4ce809f1f3a0b8c80583630d5903f608c8295096503c681183890ded03b62c384651e6e03b432f83b11fa503b67bf8f36815f0ea40bf80af2029038e2c9844707923c52062ce251d4902866e18f3280c309245874041805e04aa00ec0610142010400e406180c202860628cd50142142400e40c58142145400e40a1999a33fc285801c813b092468540799a4a40c469b40778a262d3a037c0cd025101a606d8fde803b37bc005801d00c3036c77183a9202a386c0378eb5009a0f1c2378db9074a0f4415b80c4803b002c00e806100d2336458a807707762c5a03bcb19155e2c4c03b8461158d01de06d802f11fe2614743814b029208140dc4069803a002c0348077024e140476f8b5680ef007403480770a022cba03bc01d00d2018406d802f0a022d047b7802b02522bf2034c01d1609018600e8061162a2c6c27c8b1e80c30074581801d001601dc1dd801d00c201a42808b4880d30074034806080ef01dc5a840698a022af45a081c100f2050c56b4061803a2cdc27d8b34803b002c030801d0776336200ec01d001601840348501077635ca034c00b00d202142808dac810b111c17840698016109c84a83b5042619ac06e859f0b2609b2030c01d0016027466c806900c2348c8188d3480c301846908b95137200bc06d81b9025207c46498027010a21a45f6408581b600bc0424061805e036c21380291ede42541da82130cd604a432c846b00c20b52034c09d003a01a469284f91a5101a603480291ede13e469b409d803a027467780291ede341204ec01d00160274050850101b600bc24b89ed06ca359c09481b9195207c4772860103fe021460340a18a02144c6b7409d803a002c0148427212a3dbc1da82130436085c335865905aa117c1db81e70811021674381ad0296052440940799d0e04dc2808513177e07046ce401d8016340c00e8ccc80c3117c7dd401d80c20eec6808b87028a33ec00e8d5919463b943008dc103fe3ccc2518c00803b33e41e1841f19060fa410b801d1f1a117c0868cdd0b2a1362030c079088e164c0428b8719f60924223859320b213ec6068d5d1dc2183c301865900c102160428d6080f32e1c67d809d19f2038c12483cf038a3374266821b00f20282071c0e309f635da071cc83042e3b943008dc103fe3ccc09b8e8701432474600409d9af6360c6b08d890786107c76e80f119660f3c60840778a262ce2034c0290141002e003800b19a9018e08780070016018c627806900ee29c4698842f013a2e7203bcd31163a313c2178f25173a349c48f8bf5006f389c1df811b006d01a6003800b1a622c740318c4f1a7201a47af8a7080d3002c0038b1d00c6313c69c810f089601a41d48c4f1a6210bc3ac40699a62387469340638016001c66c810f00c634c42138447163a01a453883b50cd619a43018dc11c2e03e458e8a71004234c45ce8fad1ce21ada034cb1d00d23c946934069884e389c84a83bf0c5e236a031c00b000e34c4032810f1a72018c2108b1d13923acc5388021076a19ac71086031c2e0d540868bf519ca027c81b88f10339018e6988d39163a40c4693400b80163794003806b01c601a403184af0a0a0e9c5cd406380d6112c0878007001601a4071807700c604fc37a8457029d01de031844b0eb214141d38c4c80d3001c0058069199a379409a4075804a3c12034c10f000e01ac666806900ea13cc6944075929e13cc5cf4069988a2dac1c58068808f10941f48fc9008e19d426088dc808f04fc1f48fc9021619d433e8dc10c8623743158eff008a025c20d84c302ca011c7b5834106b101ae6f7800a80d301dc1e1902907ea19ac2648f888017001c071800b2075013e2588aae8017013c08780e30016001c034806b186601d407680210caa3f2c0f58b5c81db14143c68a6e80eb141403a83a7095d01d603a8d3680d7109c03580ed076a19ac33486031b823cbc07e9025170103f65348a450f3203f451340ed988a0ed4711866b099e0ce2035c42700d6048c5cb8a6d013b04fc7a640758a0a29bc0d28b9a80d7311462480290242388a034c10f000e002c071804f00d2109c79283a907ad01a6032809d026641dc035814f01da04ec07d86cc809f001c57f800b000e3364117806901c6043c005800702aa01d45368021084e013c7104075884201d452a802102ae0e9c4288e210d8a19ac2658f8882af008421088511c4219a433682251b8217f42828b9b138226fc7ba4155824629b46908021212a21442f982130cd6325c32c81250121048e210903114d22e540108043053238847808bed16de1b52090c4cf12d501a6071800b000e336457f80691d660272076c4f317ed02764ad9031026901ae090802f207a027c07e806b03da027449983ab0411038e0038ccc8017001c66c810f0016038c66680ed02aa055c57f82dd02463c6c1d382450e35048e21385050245055e5898a69188a0b74010842f1c410556792895a81db038c66680ed15fd048e4b38a6e81db) (ReplayFast.packedGroup 6 0x28947db8a4c8027049c70583c911b2285402f846f002603241de40bd8236068a02dc78d1c8d00e602d800d007202f2069c1391e0e3ca205ecde519d900e605e8de501a6047407a8039021e36840e180f90856365a087c0f501a608440a4802301a2250c68240f581a637bc63584f918dd034e4528d08817b02f43c680d302623a742798b9100863f2c48d80231981034e01c8e3b13e902f61ce83a71c7e02f46f784f318dd02f62798bb7109e32ea02dc05b160602f45c28021028902f6006805b19ea33b40958127003e3b7c67b408f89fa33da02fc59f025a104202dc00d00b6427c02f808f09e63442047c02110a2109c24e405f80be13cc282878d169d017e02f8b0700420e74279859d1b2e32ec213892480bf2c1c27980211aa6365c113833a80b7016c02f851901ea1e34010815501a6388410980bc80bf017c04740bd82a20ed2047cb3f004236545da80bd093a214202fc8370462023c02f83b4811f08c420e8349086a0dc42ca85ed0bd20b3c089405f823a0544087405b80b6017c047878d0042034c7108fa109f23462069c0d309f2109c6d54155978613e45de41518cda17f43348dc1004212d20a4c4f91911023e41b8ebd0292052c0478021026a0884710841d02be37dc039835e82970f6427c850f1789052601082fd1e7e3b4209ac2771911017e02f80f596a613e43c68b4c80bf20dc02f85930a9a03d4071805d15fa2d2457680231e09048e1be84470bd217b47568fef05f103d655c84f91579017e02f84f90695017e5a2805f16a1016e6848837160e047402d8349076a056c61d405b823a2c1c07a843506fa048c70b8e390426016a091c043004218043028dc10bfa1aac1ee824703ae09c41168d0709f20e1a08ecbb709f22eca07ac021076a388433582130c06385c02dc0f500b5043e5a084f9167903de2cf82d7089e103a079cead12ae165419740d5857e1ada02dc3df00b5034e2138da4819f109c5a340bd884e365202dcd5309f2353a006c00d14aa016c0068cca81171424005405b801a2e04006805b011630cc075806b9fce2f7202dc00d17020034045805b017a0cc41d3851b077e033c5fb8d471a823e643078e4103aa01aa067ccd10842033c2798bf4819f036400540bd801a016c045879706620e9c168851b0662378c03280bd139a0d4411f40bd89e63352031c50900c5022e02d828d00c5016e41b8cd309f2335a023c509008d01666e08058801b022c006805b14c9016609f8059020902ee15f8150813308c42ca84d10665020e1298a9680b713cc531883709f2298202cc4e5012d004e01e8e530d9603dc05d400d811600340098553002601642798fe71bde2da45c782c900b63abc1df81bf1715016e6f78b69171e2294041843b076a19b433885fd0c560344491805b16c607845ac408389f22ee202cc01309e6016445282d11bde322c011808280b33ac402c407389f230f2009c4f30026017441b8b0c8027004c039812309f2338a039c099074e01cc64380bd1a1d01ce1d38073017a410467283bf021a06fa04cc18b00e600840bd8ce080e7108441b802100e63882009c4f30026026402e80cf106e2aea067c59d106e2bec4278aea8133004c067809909f23d7c5b840998026033c01084fd09f202647c2866d1f9617f41ee8c7703ae0b0a04cc0130131033e41b80991ebe2dca04cc02101073f2c61f401389e6004c02e84f9171a00841b88d13046204d202ec4f91615016627c8d12802720dc5868837171e20dc1d38013106e343a009c3e9084213f4010837102b2010c14c8013129a25247c28fad0cd2033c0698dc101aa1aac12586c680270fa47c28669013e0b9c6e080d5206e16e435584eb0d910036045800d00b22e4402189b100263e143348dc1012604dc5a48f991d0e2b5a009c0130106026428280210086369c21983e905323c0402e8c1f019a3e746ab40998b3a0c7c1138ce68107004c28280988027004c5a981cd00862bf47c2866d106e17f46e98b4e8027010c0878083090208b47c2866b0cd219b43018dc10bfa14d470b80931c6e03e4086813703ae3c4c009829501e62ffa041ca0d1f0a19ac30185351c2e30840868082821f010c04c83c11f0a19ac33486031b8214d404984a317b50266010804308663e147108f010cd219b406780d31b8217f435580931c6e0cfc04c89811ee902660ec824d0c7626d414f408f99d2017c670408385ca339202ec227031d016600683ef00ba023c021808318f22bb401084331f0a3c04710866b0cda20dc06682130c0617f463a8e1700b2374c07c80990816075c6c8408f96ea10ec55e8e1f1eb90176006805d01062bb44b1802108663e14710866b044e08943018c59185e0b9421e408391fa2c3a02ec00d00ba2af45ba86551775017655e8b6716ea10ec7ae8109007a181c6eb8505177e0e9c02e8b7d044a023c5d3858709061a1c041408f874e046436b405d925e0b948208345174d00366f78039021e003402e8b7518f208cc04780f9064631c202ec0eb087600e45e1839104662efc06880f516fa185c344400d821e0fac5c8800d0aa6017462c410f8072043c7f38bc916ce3084119808f1f523f2c068866d004617f45ed805b1d5e1204755410f97d6310408e81490b0e042c0874149823a339a087c37b1259022e67a810f011604aa0a2cfcb186d)))) (q (q (ReplayFast.packedGroup 6 0x40bc5a340458082342401cc00911c2019a004c08300720124004807b033a1a0a01cc083002e00260208cd500820024672859100cd002602480090216020c1e180411ede06fc0158cbe801301040048abb1bca2ed2004c441010601040068fa90cd619a4338862d0cb23704315802f001227cc6f2887f19710026006802f008a020c02080531222244c57d8b3f00563a941ff8b4d0126025c10181b9001203340b1816706120c3401c40498106022c00b808b0092010403388a3187d019e0208b0c8093022c0338591010601045758afb0056012407040678116019c0418041017a03d482f8c2c817b010405e904880cf01040338aea80930dc40208915012a0034096811104063a1439c80491c1d04460208b4d02f20fda07acdef00cd02f6020800d1cd63422033c04119ca020c01a800d122a2bec01580bd167e00bc06d80f515aa04448238445035a019c3c8854f1efa3fbc25b8f1e817b010448a800d01b6049c17b806716aa143c5a682031d15022e020800d003a313a041c03519e601062868083001a0104045814d022a003400e8505189a00a401a868300f2084c16e8fa9026602f208ac10f0117020c00b800d00823cec0974041801a010400e811d008200d44ad40418106005c041813b0292010404584f3022901060a580271c4200341018035084e010462f414b801a080c01a8041184d0526041813b006a32bc0138505067635a209dc08300f600d40e9408ba15a3cba041c0830115045601a8ca88107003408a80a7010504562798b0e81e3080c0204083825e020c04582110a0a045401a838920460524078813b0b223f9c5d1814f027e1bda09dc59118a903c608a8505006a0e240a48de51fce053c0a580f102762eca078c035027e03c20a5c13b18d505262828c89005637947b78d92822b052428288a3001a00b47ee8ce3191204540068e6b1a0d05262828d0c828f07d413c800c823b13cc08e4145806a2e1209dd02302760e54657413b842632bc4fa810b078603b2097c035027504ae01a8c80824742ac006411d98a241d464e4113806a30da087c035199504067a38ad681ab03e4234855c81071414585406380c6112202fc50109f2313201ac0ad001900ce1d48de30066146a00ac43308822b9a009c235200204bc14a8185002a06ba006c0350026001c0064047971a092468a4035806a017c009800d0a2620dc68a4035802600342808cf48027004c28680348027004c0414035806a011c2c880d481c33dbc59f400784ae1454003405f8a02011c02f8591006902863cc81390141028e08d809f007611a480586cb0d4e028c15e408394c6004c53285010106047c02340838026299402fc50101a9004e0098de500bd004e0098083161d004e00985010202009471c86011b8218142fe80e10a0242545dd405f8026140402f41019722009407bc25b04c6094435540e1872e1aaa041c5010025018e11880f30b2a12140cc4047808e379406a4047802629740708013001a28cc0318083154629ec47788eb1532011c5114083871613cc041406381ee018c0a380348107020c51040f7802629740098a270026038451980eb1439020e279808281c337bc06ac0350026003406a8a10803323d42c9801881ab0b2c5324063801a00d40098a1104ea37f41658603152626dc54c404f827e10bc01483b51c461244143821308be041c14e8cc8806b2954009c00d0026013c06a8cd900c6022c5ce8d3f008610b41da8f4d0cd619b40a186590bfa00d45fa4063801a004c02780d500c6336458e8b9d138e271469f842d076a388c334866d1b8217f444e82831ee90356009804f0b76002a04dccc905ba041c627404f81aa379400980d5001a0e3407b804f01360382027cb19009e2b7a07bc38d01c2111c2c9809b20b22c645638921155d039e083859f1991038600f8cd881ab004c00680251ede333a05fc6030cb237f41c9810708be398c674409b8b260bc420e83b5040e388a02dc3bf05d5004e02d8de500b600340328013002e003c070809b017e0b2c5ba8fa5085e19ac7118603042637f406e81070b3e2e9a05fc4f91775026e01280430936039c10986b7017e04dc1c9845f0a5a026c81e80d4813713e404d40e1802e003c24b80850296003c07084a7002e010c07386b7026e054c04284f900323a1c5ed40e1801e13e4688401380262ab2067cab7003e2afc76f8593025a23d421381231561004e00980431612246c56e401380b60034067838d003e0eec5a58013026e050c81e8ad8819f016c067805b001a2d240708012819f13cc5a380cf1e9a04dc0a1905680273d3475d80130d6d03d61f58320806b00d4725405b801a40745c4800d00b60d1c0128d09046602fc1c9845f09b902f6329866a8137143c6d6405b801a016c02fd01d1a15016e00682cb001a4074583401387c241a4307400d802629540098b81001a004c66888510cd2370435b8f99026e40f45ee400d801a004c6674039837a065a009c01300722962009c039001a004c6f28a5c8027019401c800d14ba28743c6805b002602f450880f51d7a017c04d80f9144e040407d80f7146903d62a48aa2817703ec0fb409b813613e451f83b4813719ac301828700fe02ec0138a4c80bf28ec49582ab145d004e02d81270026298c2d58ebd02da37dc04d841d1c420ed40138669148e) (q (ReplayFast.packedGroup 6 0x1404002403988be0c5201bc3c3156900c6014800708821a0c1da82130cd6180c06e80e700fd0016002800109f22e6a00ac0010289004e1658009801a001c7968001155900160008007006a003479684f9038d00060068005029a00c40048001002a387468580310012000400a800708823ea471380bb00b62faa004c00d0012095c00e8015002500260008015000a00240ac80311c3a00dc22083b51c4e19ac05d83bf0c0630644ce840b1bf900de0048031002a00040308001005200540028007098a02547d4866b0176180c32c8dfd1b663bdc08383bf13ca028c5ff4031802a0122004c015001a002400e8c5080130014006804d1da600546204001800a001c00480011dce08e4002800d03fa001c23b81af006200da000c009092e000412b8015008100260008015000a001c0048ee7047200e47b1804501d60dba022c0151a1500e600a800d04ae007400940098002005403b4001801a00140188007000211dc0fe80091dce08e401b81ae8013000400a8005000e003419b8b1e800300140038deb006a001c00a8005001a2c7c5978b4f03ea08b4026800116820f0c0048aed1f5203ac3358ad70cb212241c7848708be01140d74001806a00540038b2f12320014262809500122bb47d4866b0cd219646e0803908be0e3c1c983bf0002028c0804039800e0054002822d169e14b41a54037815604a200ac00d000a053400a8035008e13e401b850100f100de28084f9008e00e400a8037000a001c2628095138611047138fa9077e02ec0518bf2808f140401c804b008e13e400380050472005401b8d37054212a45f9404789f2011a025c005000e13e44608047802a140458d4039802a00d427c85011a49005601c82cb002900e60028037001a001c79680150072012c01a8047050e04fc677404b82b200d40068109020e01c407e8d48808f3ea401b4039806e00e47d48015000e0014116803701760034026800708e200c401a898f17c240f404f811b0796402c76380df014a11a406380c080730014003822d0a5a00d40474015806e00e40038005045a11dc47a800d03ea261c02582ad127e3cb40ac8031002a05841d5812900ce216405580d50a8e1f92022c2cf0fe100e6003800d1e5a017201bc039006e0034002814d00bd00de02282cb006d01160898039800a00340a3801c806f003401b801d000a001c6f58adc806f00340038f2d15ba00260918005808a00e4041804500720024027848f009e00e40228005008e247c2178159001a32ec01b8bda808f013c01c8005008a00242478cc0801300240028cd6808b01140278039129e0114027800520be3302022c005007201640228fa900e619a2022c00d008e0eac01c8005088200d4003801f001205640228b57089e00b431f8366808b013c00280450056001c01c84410b26188426c800680b300d4003801f009e00240028039193a350469d8cd90056124422f8eb6808f00e40028441009e00241da866b0cd219646e080590a26369c09f8047012d016664e87891a890026004803900b2020e08486650072001401a8657195101660048007007200d40278059003e110401480071c420ed4109866b01ba164c05f40598012013c0148005007232ec7d480c5001d013e01a800519e9002600680071e5a2c3c002c0050a0200e4004838b009e094c82f8c98809f013c0028501199d0026280810f000b13e4004800f001200d401c8005004e020c7ad860100b233ba041c035009e33b2002c009009e00e401a8ca5194e094c02c80050c023d6a004c04f001a001c79684fd09f200e40ac801500120e2c225808300560f5422e82b104060eac239883108be064c0cc84bf1fde21f2041c04f00722bd41298af6809f021404185010072001c045804f19a1022e280810f010b020c1658083000e00e4220812b004e146401a839f1c41020e003850109fa021466c85930072020c26c845f08e63342041c083010b002400680071e5a00e40ac8b091f4a11cc334845f1cc606ec5808ac506f21a82041c501021d01ce6e08d97027e027404b4061800e00d46a0804f1a5101166f28afc8083093c0068061169e0eac3984009806a00240064039808200e40228073062631440c38081a12a31c2039c03518c214046224045808201141cc8039188200e40394067801a0eac0268007098a025401785b11e0606e2022c1130073010401c808300ce02140228029001a007400384c5012a003c3c4850f08c6198432d8c910c1619b407c8081076a084c20e808b1ede368a045c37d1ea617ac072404580ce13e402240858052322427c8f6f1975019e01a806719e9020e041808b0052003400e8007001e021428c80b88117001c0428134810700d4006801d00ce35bc2878e7d1ae5019e01a8120809300d467a4045801a003c00e4041800e00d400f8041008a31846178c7118f6109c0158f6f076a31bc3358c7f1d6d01160068007008a3cb40208312808b2b74020c00d003a03c40068007003a3cb402e8b0e8073131c00640138a2631d2004c33d000f001c0208cd50106005c0208b8f001a00240a68039001a00240fa8049008200d4022806701d6004c56a81190825019e0098b3e808b00340268039009200240ac808300823394022843b02163d1433586711c8218ac2258067045638d439080cd02d20f0c187892c80cf) (ReplayFast.packedGroup 6 0x3f9c042401b8246017200cc001000a3cb42c88de50226006400d8437021603ac811806c8037039c27780788033033c27780d4802b375c241400b801201cc01980048003006402c83c3002a00f4014800b02b201ec00083ef003a01fc00d80f9021a044c0048e830cb20714224808080373a9c74b400b807a006c010804302b201ec000803b001600641f7801500b23a0c332866101f204342ff811300ae194414a80cd0515006e0ac803d00f6000400d8008807b00f400c8015000a00fc4268062807f005403184fb00de2294039403d80a600540468004803300640ac800d007a0164004803f00ed00660038159001a00f400a807b0002049c76f825700ca0064023800b075e23243af856700cd01660ac800d02b201ec02c403d82b2003403d803c81030084739407f81562134062406988ca3cdc111868e802b37bc0ac806904ae007400a800c80fb13d4060406980d201dc0ac8017001901a60ac800b01ca02a40164063811a01da01fc029049203dc5d840158492095c01f801480b3002c0394051844603b2023cde1008d00f6000801ba1560072005c005000200f400e800b001200840288481023a1aac15c860f019a180c00d807f021a044a028c01d001201dc124803f9762087c075400b807e0164010800b023a1aac30885fd07ba3af406781e301c1002e00585bb00a1016600e805d1d7a005201ec00105a200f201fcf1b000d00f60028001007e0164240822d1d5e3a84034803d179615c4004807d021a040c031811280fb3c740eb81b1035e121c058813d00dd01a675e800680c70274172809480b303ac022c4ef00dd00f623e83cd1ca500060098037000a000400e80771dca18046e08e8d0011005602c84f501e1000601b80050002005401e8045003d012600b8072808b011402480631d8a01ca031c009024a0dc403180688093044c086822105be01ca022c497008900f60028015006e012401e883700dd00f601e81250102010c07581410c02182c6e08093026e028c1f581030d8201f201eceb302260434110870b0c12180430386411b82375c01e86ab048e03ac78e81d7025d00f6086803d010603c41d384c10b0e135422f839b077e100406240499d66009c024808103c2216c78e81370206028e85b809481033acc004404982261c2c30285fd031a002200ac0070003004c000800d002a014c02481d100ed01260298021092e01240878111059a060c1318e3880a700740044015800200540068497003f003c0394001802a003400f8053075e0204000820a810300dc464802103c23b1442d8137022a40f404b40458176005c095401f80260054006801f003a030c04180591dba011200fc00d0012049c06d82f70102049c06d82f7003e019a040c0bb002e13dc05e40479bfe406c05b40158f1a00340988013004205b402380810146038c0388067002a0252051c0f501d2249c0474081808613bc0a0808101460c94300404782da0f24093803d0096022c0a18f59019a02d405b80c9059e0f4c20e844701b2011a098cf25001104be12184f104e20df403340a981d602a4039412d823a0ae2095c4ef018104a627780ea817702ec05480f48247379400240558046010c0ed805481e7010c079412188860f9a079c5691d19032e065894081330dcc079809880030004206411d8002083a08dc0011ff5045600088ae8227000466e4111800225ba087c00112e104260008a128203000457240fd800227da07ac0011b0d03c60008a8881d7000467f40e980023602073c00118c903960008d1e81c3000469540d5800235e2067c0011aed031e0008d74818b000454240c3800229f2060c0011abd02fe0008d58817b00046b140bb8002357205cc00118b502ae0008d2c814b000462340a38002303204ec0011329025e0008c00812b00045f1408f8002303a045c00117ad02160008a2a810700045434081800235fa03cc00118c501de0008ccc80e700046754071800233ea037c00119f9019e0008d0280c300045c3405f8002340202ec0011505016e0008a3680b30004535404f8002328a025c001195901260008c94808f000465a404580022922020c001185100de0008c82806b0004655403180022bca016c001164d00ae0008b14802b10a406c400d8002003461c4013800230e2006cdef000900260008a5a800f000467c4005960a00060028035000200245d68029002a3dbc5db4005802a00240188441000a00040038035001a2eb455e8013176e00b408f8ba702160d6c7b78d7d005618ac5be806f02d100c60048001000e003455e8b751e5a007200ac01500620004004800d000a05345be8217006a2eb434180150062003412b801d001200d40c3808118c100c600480011bca2af200ac0150012004c01b8cd6802700240008007001a2af47968b9e80130054020803100260034002814d001200a403d80e90d0500c60208013002a00242808030808300540048037001a000402240138026005201bc3990009002600a8009006e14040008b80806f00140008007001a3cb455b8ab5006e0ee41fa802b0b0223d45554009808200240238007001a00b431f800500020eac280815917323324061813116ba053c1c14047801200042808aae808300040068041008b00745b44041800a00040038035001a3cb40678aa8800b00140008b90800b))) (q (ReplayFast.packedGroup 5 0xb54109810708be332414e8d34801f003c00d800d80020924008800c803700040078019801630ca007c003008625042fd86590c0601d4079800b0002003c00bc00b000603cc2338de501c1003e01280051bfa38e407c8213013634fc04881908007003c00580010006040405280b909f601e41d38ee909ea039a001c00b001e0344001802d01ca01540278deb00f9000e091801700063a343098629000a02241b680f902260d6c0db80068007034400580e10056000c035401781a2005402a8031006a115c001808a802b002c03b400f801e0084021800b0002005405280b9041a0a5c0738ecd00f1005600580d10259003e0058001001e02941248011830e2ec2007c00b01a2239415c824901c1002e00780110026034400580211eb204e400a809480230044009401580421dc2008c00b11ca001a007c00f0012002c0098017086e006c00c8ee301d60eb423d85b5077e004410982291fd2044c00a86068037005c00d800b00264084039401b808a3ad40754017802e235c00cc497003e002a00bc00b0032232400c80070016006c00b822d04ae01940fa801300e6007401181130b3e0374339802701f20fc41fe82950336037c6c8847f08e20efc31a80cd01ae048407e8254804f00e464840238016004c03380ef00e100761168ed08037002c262804880333c940034017802e0302007c00f00320024005806f003603ac771801e8037002c00984c10236001c7f48601020a01c2007c01900de0024005800f1cba01ca00cc0190036002c00980732042001a00dc0190252125c0058013000201cc01b8463192203e407d8107012a044c13482310132113a00cc1290262002480a804d1c360efc23780190606116c0c482b7015d00660058013006e009c0038095086e0d546ec90028017001400e800b0026034400d843708ce00647f38096803b0014758801d0016000401480e70182119c0114029803a002c006802908ce01ca014c00b001a0074002802904563d8c05f8075018d00a60218123006a032c05f401d800a002c000801d01ce154c0898023021610ac07440238246035200ec0050016004c06885530226006c21b810b003210ac00e804b1d3a045c04a401d8b0e042c21b80231de217ec7208357010e100a00dc123000d006607f80d28017006400580050036004c00e843704563cb474e80f90542045c2c8808f02d6044c2c3845f0cf1004e00080128037001400c88e1000d00660058001000a00641e1801b00120f0c79685910226042c01b805101d5006e020805b1e5a039c2c884c10226161c0344019800a0064053801a8033002c00080190212016c00d801d8542) (q (ReplayFast.packedGroup 3 0xc0008de5000d0006005800f078610dc0008077001a0252000c0170006002c0008de5049e04740038437022e379408f81130216112c3e74003801e005400280a1012a003c00a8011000a005c0018001003204645d482e7013e001c004809d1e4240f4829802f0f6a3be423483c50a6e39bc498905d01660a7200cc24902260d6c083821b1bfa13ec30486010c7a37041338f3303ae04dc81e805d1cd2033a008c0110009005e07584f500290046810800f80e6000c0568008801b04e48018f2b1e65000e0008003001a0062001c003008625042fd86590c06034403a846701e6003c0058011002e0012008ce291bfa) (ReplayFast.packedGroup 0 0x30805f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22166 : (runProg 6 (evenMask 217) (s22166,get4 s22166 0) p22166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h85 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u111 := (R u103 (R u101 (R u99 Z1995 99) 101) 103)
  have u119 := (R u103 (R u101 (R u99 Z1996 99) 101) 103)
  have u71 := (R u103 (R u101 (R u99 Z1997 99) 101) 103)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5180,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1033,Z6689,Z1033,Z1033⟩,⟨(R Z2354 u38 38),(R Z7354 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3372⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5656,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6846 u119 119),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2586,(R (R Z7491 u21 21) u85 85),Z2586,Z2586⟩,Z3752⟩,⟨⟨Z679,Z6060,Z679,Z679⟩,⟨Z1508,(R (R Z6960 u21 21) u85 85),Z1508,Z1508⟩,⟨(R u56 Z2869 56),(R (R (R (R Z7610 u21 21) u85 85) u104 104) u119 119),(R u56 Z2869 56),(R u56 Z2869 56)⟩,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R Z6395 u119 119),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1654,(R (R (R Z7095 u21 21) u71 71) u85 85),Z1654,Z1654⟩,⟨Z3158,(R (R Z7809 u104 104) u111 111),Z3158,Z3158⟩,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5283,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R Z6745 u71 71),Z1112,Z1112⟩,⟨Z2437,(R Z7395 u119 119),Z2437,Z2437⟩,Z3451⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5737,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1378 91),Z6880,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u56 Z2654 56),Z7519,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3861⟩,⟨⟨Z707,(R (R (R Z6120 u21 21) u71 71) u85 85),Z707,Z707⟩,⟨Z1537,Z6986,Z1537,Z1537⟩,⟨(R u121 Z2932 121),Z7646,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z920,(R (R Z6433 u21 21) u85 85),Z920,Z920⟩,⟨(R u99 Z1799 99),(R Z7122 u71 71),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z3206,(R Z7840 u119 119),Z3206,Z3206⟩,Z5072⟩⟩,⟨⟨⟨Z88,Z5403,Z88,Z88⟩,⟨(R Z1145 u85 85),Z6792,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2453 44),(R (R (R Z7421 u21 21) u85 85) u119 119),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3572⟩,⟨⟨(R u27 Z524 27),Z5820,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1399 27),Z6917,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2703 37),(R (R Z7559 u111 111) u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z737,Z6269,Z737,Z737⟩,⟨(R u27 Z1571 27),(R Z7025 u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2953 57),(R (R Z7680 u111 111) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z6479,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2122,(R Z7169 u71 71),Z2122,Z2122⟩,Z3267,Z5096⟩⟩,⟨⟨⟨Z176,Z5478,Z176,Z176⟩,⟨(R u56 Z1210 56),(R (R Z6814 u21 21) u85 85),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2553,(R Z7451 u119 119),Z2553,Z2553⟩,Z3641⟩,⟨⟨Z608,(R (R Z5978 u21 21) u85 85),Z608,Z608⟩,⟨(R Z1473 u21 21),Z6935,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R (R Z7583 u21 21) u85 85) u111 111),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z790,(R Z6343 u119 119),Z790,Z790⟩,⟨Z1631,(R Z7062 u71 71),Z1631,Z1631⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7746 u104 104) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨Z1005,Z6523,Z1005,Z1005⟩,⟨(R u44 Z2236 44),(R (R Z7322 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3306,Z5136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5185,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1037,(R Z6696 u119 119),Z1037,Z1037⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7371 u104 104),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3378⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5675,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6860 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2591,(R (R Z7497 u21 21) u85 85),Z2591,Z2591⟩,Z3786⟩,⟨⟨Z686,Z6080,Z686,Z686⟩,⟨Z1512,(R (R (R Z6966 u21 21) u85 85) u111 111),Z1512,Z1512⟩,⟨(R u56 Z2873 56),(R (R Z7620 u21 21) u85 85),(R u56 Z2873 56),(R u56 Z2873 56)⟩,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),(R (R Z6406 u21 21) u85 85),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1658,(R (R (R Z7101 u21 21) u71 71) u85 85),Z1658,Z1658⟩,⟨Z3179,(R (R Z7813 u104 104) u119 119),Z3179,Z3179⟩,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5331,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1132,Z6768,Z1132,Z1132⟩,⟨(R u44 Z2441 44),(R Z7403 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3472⟩,⟨⟨(R u74 Z491 74),(R Z5776 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1382 91),(R Z6886 u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2662,(R Z7529 u119 119),Z2662,Z2662⟩,Z3873⟩,⟨⟨Z711,(R Z6156 u71 71),Z711,Z711⟩,⟨Z1545,Z6995,Z1545,Z1545⟩,⟨(R u121 Z2936 121),(R Z7650 u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z928,(R (R Z6437 u21 21) u85 85),Z928,Z928⟩,⟨(R u99 Z1848 99),(R (R Z7129 u71 71) u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z3210,(R Z7845 u111 111),Z3210,Z3210⟩,Z5082⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5411,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R Z6798 u104 104),Z1158,Z1158⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),Z7428,(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3591⟩,⟨⟨(R u91 Z554 91),Z5854,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),Z6921,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u56 Z2755 56),(R (R Z7567 u21 21) u85 85),(R u56 Z2755 56),(R u56 Z2755 56)⟩,(R Z4587 u36 36)⟩,⟨⟨Z751,Z6281,Z751,Z751⟩,⟨(R u91 Z1586 91),(R (R Z7029 u111 111) u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2975 121),Z7691,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6484,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2161 74),(R (R Z7294 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u56 Z3273 56),Z5101⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5487,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1228,Z6819,Z1228,Z1228⟩,⟨Z2563,(R Z7474 u111 111),Z2563,Z2563⟩,Z3689⟩,⟨⟨Z621,Z6006,Z621,Z621⟩,⟨(R Z1494 u85 85),Z6942,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u56 Z2813 56),(R (R Z7587 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R Z6351 u21 21) u85 85),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,(R (R (R Z7069 u21 21) u71 71) u85 85),Z1640,Z1640⟩,⟨Z3074,(R Z7759 u111 111),Z3074,Z3074⟩,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨Z1016,(R Z6550 u111 111),Z1016,Z1016⟩,⟨(R u37 Z2278 37),(R (R Z7329 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3314 u120 120),(R Z5155 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5199,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,(R (R Z6718 u21 21) u85 85),Z1041,Z1041⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7375 u104 104) u119 119),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3385⟩,⟨⟨(R Z321 u8 8),Z5693,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u74 Z1345 74),Z6871,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u99 Z2623 99),Z7501,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3816⟩,⟨⟨(R u74 Z698 74),Z6089,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1518,(R (R Z6970 u21 21) u85 85),Z1518,Z1518⟩,⟨(R u56 Z2877 56),(R (R (R (R Z7625 u21 21) u85 85) u111 111) u119 119),(R u56 Z2877 56),(R u56 Z2877 56)⟩,(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z896,(R (R (R Z6417 u21 21) u85 85) u104 104),Z896,Z896⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R (R Z7105 u21 21) u71 71) u85 85) u119 119),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z3194,(R (R Z7817 u104 104) u119 119),Z3194,Z3194⟩,Z5026⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5375 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,Z6776,Z1136,Z1136⟩,⟨Z2445,Z7410,Z2445,Z2445⟩,Z3508⟩,⟨⟨(R u74 Z504 74),Z5796,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1387 91),(R Z6890 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2687,(R Z7543 u104 104),Z2687,Z2687⟩,Z3877⟩,⟨⟨(R u74 Z715 74),(R (R Z6241 u21 21) u85 85),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1551,Z7000,Z1551,Z1551⟩,⟨(R u121 Z2941 121),(R Z7664 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z932,(R (R (R Z6441 u21 21) u85 85) u119 119),Z932,Z932⟩,⟨(R u37 Z1885 37),(R (R Z7151 u71 71) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3234,(R Z7851 u119 119),Z3234,Z3234⟩,Z5087⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5443,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R Z6804 u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7432 u119 119),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3614⟩,⟨⟨(R u44 Z583 44),Z5868,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1425 91),(R Z6927 u111 111),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u56 Z2768 56),(R (R (R Z7573 u21 21) u85 85) u111 111),(R u56 Z2768 56),(R u56 Z2768 56)⟩,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z773 u111 111),(R (R Z6298 u21 21) u85 85),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1596 91),Z7033,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2979 121),Z7720,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z6496,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2219 u108 108) u111 111),Z7304,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u56 Z3279 56),Z5109⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5530,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1249 u120 120),Z6826,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2574,(R (R Z7481 u111 111) u119 119),Z2574,Z2574⟩,Z3696⟩,⟨⟨(R Z665 u69 69),(R Z6030 u71 71),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1500,Z6949,Z1500,Z1500⟩,⟨(R u56 Z2861 56),(R (R Z7593 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z815,(R Z6371 u104 104),Z815,Z815⟩,⟨Z1646,(R Z7078 u71 71),Z1646,Z1646⟩,⟨(R Z3102 u108 108),Z7765,(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z1025,(R Z6616 u104 104),Z1025,Z1025⟩,⟨Z2330,(R Z7338 u111 111),Z2330,Z2330⟩,Z3319,Z5165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5233,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z6732 u71 71),Z1108,Z1108⟩,⟨Z2401,(R Z7386 u119 119),Z2401,Z2401⟩,Z3403⟩,⟨⟨Z406,(R Z5710 u36 36),Z406,Z406⟩,⟨Z1355,(R (R Z6876 u111 111) u119 119),Z1355,Z1355⟩,⟨(R u56 Z2648 56),(R Z7507 u111 111),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3854⟩,⟨⟨(R u74 Z703 74),(R Z6096 u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1527,(R Z6977 u111 111),Z1527,Z1527⟩,⟨(R u57 Z2918 57),(R (R (R Z7630 u21 21) u85 85) u119 119),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z908,(R (R Z6426 u21 21) u85 85),Z908,Z908⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7113 u71 71) u111 111),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z3201,(R Z7836 u111 111),Z3201,Z3201⟩,(R Z5063 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5385,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z6787,Z1140,Z1140⟩,⟨Z2449,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2449,Z2449⟩,Z3536⟩,⟨⟨(R u74 Z509 74),Z5809,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1391 91),(R Z6897 u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2695 u120 120),Z7554,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3882⟩,⟨⟨Z726,Z6250,Z726,Z726⟩,⟨(R u27 Z1564 27),(R Z7015 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2947 57),Z7675,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z936,Z6456,Z936,Z936⟩,⟨(R u121 Z2093 121),(R (R Z7163 u71 71) u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3263 u111 111) u119 119),Z5091⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5467 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1202,(R (R Z6808 u21 21) u85 85),Z1202,Z1202⟩,⟨(R u121 Z2523 121),(R Z7442 u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3633⟩,⟨⟨Z596,Z5956,Z596,Z596⟩,⟨(R u91 Z1429 91),Z6931,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z7577 u21 21) u85 85),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z777,Z6333,Z777,Z777⟩,⟨Z1618,(R Z7054 u71 71),Z1618,Z1618⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7742 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨Z992,Z6519,Z992,Z992⟩,⟨(R u44 Z2229 44),Z7317,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3297,Z5129⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6836,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2581,(R Z7486 u119 119),Z2581,Z2581⟩,Z3745⟩,⟨⟨Z671,Z6048,Z671,Z671⟩,⟨Z1504,Z6955,Z1504,Z1504⟩,⟨(R u56 Z2865 56),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z6390,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1650,(R (R Z7087 u71 71) u104 104),Z1650,Z1650⟩,⟨(R u57 Z3118 57),(R Z7805 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z1029,(R Z6654 u111 111),Z1029,Z1029⟩,⟨Z2348,Z7347,Z2348,Z2348⟩,Z3351,Z5175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5181,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1034,Z6691,Z1034,Z1034⟩,⟨(R Z2355 u38 38),Z7356,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3373⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5663 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6857 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2588,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2588,Z2588⟩,Z3756⟩,⟨⟨Z680,Z6062,Z680,Z680⟩,⟨Z1509,(R (R Z6961 u21 21) u85 85),Z1509,Z1509⟩,⟨(R u56 Z2870 56),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u56 Z2870 56),(R u56 Z2870 56)⟩,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R (R Z6401 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1655,(R (R (R Z7096 u21 21) u71 71) u85 85),Z1655,Z1655⟩,⟨Z3172,(R (R (R Z7810 u104 104) u111 111) u119 119),Z3172,Z3172⟩,(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5305,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,(R (R Z6746 u71 71) u119 119),Z1113,Z1113⟩,⟨Z2438,Z7396,Z2438,Z2438⟩,Z3458⟩,⟨⟨(R u65 Z443 65),Z5750,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R Z6881 u119 119),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2656,(R Z7523 u104 104),Z2656,Z2656⟩,Z3862⟩,⟨⟨(R u74 Z708 74),(R Z6126 u71 71),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1538,Z6988,Z1538,Z1538⟩,⟨(R u121 Z2933 121),(R Z7647 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z922,(R (R Z6434 u21 21) u85 85),Z922,Z922⟩,⟨(R u99 Z1801 99),(R Z7124 u71 71),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z3207,(R Z7842 u119 119),Z3207,Z3207⟩,Z5073⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5405,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1146 u85 85),(R (R Z6793 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2454 44),(R (R Z7422 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3574⟩,⟨⟨(R u91 Z544 91),Z5837,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z6918,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2708 37),(R Z7564 u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z739,Z6270,Z739,Z739⟩,⟨(R u91 Z1580 91),Z7026,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2954 57),Z7682,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z964 91),Z6480,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2128 44),(R (R Z7170 u71 71) u119 119),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3268,Z5097⟩⟩,⟨⟨⟨Z181,Z5479,Z181,Z181⟩,⟨(R u56 Z1214 56),(R (R Z6815 u21 21) u85 85),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2557,(R Z7464 u104 104),Z2557,Z2557⟩,Z3661⟩,⟨⟨(R Z616 u108 108),Z5982,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1476,Z6936,Z1476,Z1476⟩,⟨(R u56 Z2808 56),(R (R Z7584 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R Z6344 u119 119),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1632,(R Z7064 u71 71),Z1632,Z1632⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7747 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨Z1008,Z6524,Z1008,Z1008⟩,⟨(R u44 Z2239 44),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3309,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5190,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1038,Z6700,Z1038,Z1038⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7372 u104 104) u111 111),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3380⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5677,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6861 u104 104) u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2592,(R (R Z7498 u21 21) u85 85),Z2592,Z2592⟩,Z3787⟩,⟨⟨Z687,(R Z6082 u111 111),Z687,Z687⟩,⟨Z1513,(R (R Z6967 u21 21) u85 85),Z1513,Z1513⟩,⟨(R u56 Z2874 56),(R (R (R Z7621 u21 21) u85 85) u119 119),(R u56 Z2874 56),(R u56 Z2874 56)⟩,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z6408 u21 21) u85 85),Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7102 u21 21) u71 71) u85 85) u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z3180,(R Z7814 u104 104),Z3180,Z3180⟩,Z5005⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5338,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,(R Z6771 u104 104),Z1133,Z1133⟩,⟨(R u44 Z2442 44),Z7405,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3475⟩,⟨⟨(R u74 Z497 74),(R Z5780 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1383 91),(R Z6887 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u56 Z2665 56),(R Z7540 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3874⟩,⟨⟨Z712,(R Z6158 u71 71),Z712,Z712⟩,⟨Z1547,Z6997,Z1547,Z1547⟩,⟨(R u121 Z2937 121),(R Z7661 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z929,(R (R Z6438 u21 21) u85 85),Z929,Z929⟩,⟨(R u99 Z1854 99),(R Z7133 u71 71),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z3211,(R (R Z7846 u111 111) u119 119),Z3211,Z3211⟩,Z5083⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5417,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z6800,Z1167,Z1167⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),(R Z7429 u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3596⟩,⟨⟨(R u91 Z555 91),Z5855,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),Z6922,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u56 Z2757 56),(R (R Z7568 u21 21) u85 85),(R u56 Z2757 56),(R u56 Z2757 56)⟩,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z753,Z6282,Z753,Z753⟩,⟨(R u91 Z1590 91),(R Z7030 u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2976 121),Z7693,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z6486 u119 119),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u74 Z2162 74),Z7296,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u56 Z3275 56),Z5103⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5492,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1229,(R Z6821 u104 104),Z1229,Z1229⟩,⟨Z2570,Z7475,Z2570,Z2570⟩,Z3690⟩,⟨⟨Z640,(R Z6021 u119 119),Z640,Z640⟩,⟨(R Z1495 u85 85),Z6943,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u56 Z2815 56),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z809,Z6353,Z809,Z809⟩,⟨Z1641,(R Z7070 u71 71),Z1641,Z1641⟩,⟨(R Z3099 u108 108),(R (R Z7761 u111 111) u119 119),(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z6562 u119 119),Z1018,Z1018⟩,⟨(R u37 Z2285 37),(R (R (R Z7330 u21 21) u85 85) u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3315 u120 120),Z5159⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5214,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z6723 u104 104),Z1095,Z1095⟩,⟨Z2388,(R Z7383 u111 111),Z2388,Z2388⟩,Z3386⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5700,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u74 Z1347 74),(R Z6872 u119 119),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u99 Z2630 99),Z7502,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3823⟩,⟨⟨Z700,Z6091,Z700,Z700⟩,⟨Z1520,Z6972,Z1520,Z1520⟩,⟨(R u56 Z2878 56),(R (R Z7627 u21 21) u85 85),(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z898,(R (R (R Z6418 u21 21) u85 85) u104 104),Z898,Z898⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7106 u21 21) u71 71) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z3198,(R Z7833 u111 111),Z3198,Z3198⟩,Z5029⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5376 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,(R (R Z6780 u21 21) u85 85),Z1137,Z1137⟩,⟨(R u44 Z2446 44),(R (R Z7411 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3509⟩,⟨⟨(R u74 Z506 74),Z5799,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1388 91),(R Z6891 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2688,(R (R Z7544 u104 104) u119 119),Z2688,Z2688⟩,Z3879⟩,⟨⟨(R u74 Z716 74),(R (R Z6242 u21 21) u85 85),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1552,(R Z7010 u104 104),Z1552,Z1552⟩,⟨(R u121 Z2942 121),(R (R Z7665 u104 104) u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z933,(R (R (R Z6442 u21 21) u85 85) u119 119),Z933,Z933⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z7159 u71 71),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R (R Z3258 u111 111) u119 119),Z5088⟩⟩,⟨⟨⟨Z141,Z5445,Z141,Z141⟩,⟨(R (R Z1199 u71 71) u119 119),Z6805,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u57 Z2490 57),Z7438,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3616⟩,⟨⟨(R u44 Z585 44),Z5872,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1426 91),Z6928,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2771,(R (R Z7574 u21 21) u85 85),Z2771,Z2771⟩,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R Z6317 u104 104),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨(R u91 Z1598 91),(R Z7034 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2980 121),(R Z7721 u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),Z6510,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 Z2224 44),(R (R Z7307 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u56 Z3281 56),Z5112⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5556,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6827 u119 119),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2577,Z7483,Z2577,Z2577⟩,Z3726⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6038,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1501,(R Z6951 u104 104),Z1501,Z1501⟩,⟨(R u56 Z2862 56),(R (R Z7594 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z819,Z6379,Z819,Z819⟩,⟨Z1647,(R Z7079 u71 71),Z1647,Z1647⟩,⟨(R Z3103 u108 108),(R Z7768 u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z1026,(R Z6625 u104 104),Z1026,Z1026⟩,⟨Z2341,Z7339,Z2341,Z2341⟩,Z3322,Z5169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5261,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R Z6733 u71 71),Z1109,Z1109⟩,⟨(R Z2406 u39 39),(R Z7388 u111 111),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3441⟩,⟨⟨(R Z429 u10 10),Z5732,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1362 27),(R Z6877 u111 111),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2649,Z7509,Z2649,Z2649⟩,Z3858⟩,⟨⟨(R u74 Z704 74),(R Z6106 u71 71),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1530,Z6978,Z1530,Z1530⟩,⟨(R u57 Z2925 57),(R (R Z7631 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z911,(R (R Z6428 u21 21) u85 85),Z911,Z911⟩,⟨(R Z1762 u97 97),(R Z7114 u71 71),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z3202,Z7837,Z3202,Z3202⟩,Z5065⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5388,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1141,Z6789,Z1141,Z1141⟩,⟨Z2450,(R (R Z7417 u21 21) u85 85),Z2450,Z2450⟩,Z3539⟩,⟨⟨(R u74 Z510 74),Z5814,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1392 91),(R Z6898 u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2696 u120 120),(R Z7555 u119 119),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3883⟩,⟨⟨Z728,Z6252,Z728,Z728⟩,⟨(R u27 Z1565 27),(R Z7022 u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2949 57),(R Z7676 u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z938 27),Z6470,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u121 Z2106 121),(R (R (R Z7165 u71 71) u111 111) u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3264,(R Z5092 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5470 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 Z1205 56),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2529 121),(R Z7445 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3635⟩,⟨⟨(R u74 Z602 74),(R Z5958 u71 71),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1430 91),Z6932,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2801 u117 117) u120 120),(R (R Z7578 u21 21) u85 85),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z778,Z6335,Z778,Z778⟩,⟨Z1620,(R (R (R Z7055 u21 21) u71 71) u85 85),Z1620,Z1620⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7743 u104 104) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z1001,Z6520,Z1001,Z1001⟩,⟨(R u44 Z2230 44),(R Z7318 u119 119),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3300,Z5131⟩⟩,⟨⟨⟨Z247,Z5601,Z247,Z247⟩,⟨Z1254,(R Z6837 u119 119),Z1254,Z1254⟩,⟨Z2583,(R Z7488 u119 119),Z2583,Z2583⟩,Z3746⟩,⟨⟨Z673,(R (R Z6050 u21 21) u85 85),Z673,Z673⟩,⟨Z1505,Z6956,Z1505,Z1505⟩,⟨(R u56 Z2866 56),(R (R (R (R Z7607 u21 21) u85 85) u104 104) u111 111),(R u56 Z2866 56),(R u56 Z2866 56)⟩,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z826,Z6391,Z826,Z826⟩,⟨Z1651,(R Z7092 u71 71),Z1651,Z1651⟩,⟨(R u121 Z3132 121),(R (R Z7806 u104 104) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z1030,(R Z6656 u111 111),Z1030,Z1030⟩,⟨(R Z2350 u38 38),Z7349,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3352,Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5182,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1035,Z6692,Z1035,Z1035⟩,⟨Z2367,Z7358,Z2367,Z2367⟩,Z3375⟩,⟨⟨(R Z272 u38 38),(R Z5670 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6858 u104 104) u111 111),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2589,(R (R Z7495 u21 21) u85 85),Z2589,Z2589⟩,Z3757⟩,⟨⟨Z681,Z6064,Z681,Z681⟩,⟨Z1510,(R (R (R Z6963 u21 21) u85 85) u104 104),Z1510,Z1510⟩,⟨(R u56 Z2871 56),(R (R (R Z7618 u21 21) u85 85) u111 111),(R u56 Z2871 56),(R u56 Z2871 56)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z6402 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1656,(R (R (R Z7097 u21 21) u71 71) u85 85),Z1656,Z1656⟩,⟨Z3174,(R (R Z7811 u104 104) u111 111),Z3174,Z3174⟩,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5312,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z6765,Z1114,Z1114⟩,⟨Z2439,(R (R Z7398 u21 21) u85 85),Z2439,Z2439⟩,Z3469⟩,⟨⟨(R u65 Z450 65),Z5751,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),Z6882,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u56 Z2658 56),Z7525,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3866⟩,⟨⟨(R u74 Z709 74),(R Z6128 u71 71),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1539,(R Z6990 u119 119),Z1539,Z1539⟩,⟨(R u121 Z2934 121),Z7648,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z6435 u21 21) u85 85),Z924,Z924⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z7125 u71 71),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z3208,(R Z7843 u111 111),Z3208,Z3208⟩,Z5076⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5409,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1147,Z6794,Z1147,Z1147⟩,⟨Z2455,Z7424,Z2455,Z2455⟩,Z3575⟩,⟨⟨(R u91 Z548 91),Z5841,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),(R (R Z6919 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2753,Z7565,Z2753,Z2753⟩,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨Z742,Z6272,Z742,Z742⟩,⟨(R u91 Z1584 91),(R Z7027 u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2973 121),(R Z7683 u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6481,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u74 Z2150 74),(R (R Z7172 u71 71) u119 119),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u56 Z3269 56),Z5099⟩⟩,⟨⟨⟨Z182,Z5480,Z182,Z182⟩,⟨(R u56 Z1219 56),(R (R (R Z6816 u21 21) u85 85) u119 119),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2560,(R Z7465 u104 104),Z2560,Z2560⟩,Z3663⟩,⟨⟨Z618,(R Z5998 u104 104),Z618,Z618⟩,⟨Z1477,(R Z6938 u104 104),Z1477,Z1477⟩,⟨(R u56 Z2810 56),(R (R Z7585 u21 21) u85 85),(R u56 Z2810 56),(R u56 Z2810 56)⟩,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R (R Z6349 u21 21) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1634,(R Z7065 u71 71),Z1634,Z1634⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7755,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z1011,(R Z6528 u119 119),Z1011,Z1011⟩,⟨(R u44 Z2242 44),(R (R Z7326 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3311 u120 120),(R Z5150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5191,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1039,(R Z6704 u119 119),Z1039,Z1039⟩,⟨(R Z2378 u109 109),(R Z7373 u104 104),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3382⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5678,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1329,(R Z6862 u104 104),Z1329,Z1329⟩,⟨Z2593,(R (R (R Z7499 u21 21) u85 85) u119 119),Z2593,Z2593⟩,Z3811⟩,⟨⟨Z691,(R Z6084 u111 111),Z691,Z691⟩,⟨Z1514,(R (R Z6968 u21 21) u85 85),Z1514,Z1514⟩,⟨(R u56 Z2875 56),(R (R (R Z7623 u21 21) u85 85) u111 111),(R u56 Z2875 56),(R u56 Z2875 56)⟩,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z887,(R (R Z6410 u21 21) u85 85),Z887,Z887⟩,⟨Z1712,(R (R (R Z7103 u21 21) u71 71) u85 85),Z1712,Z1712⟩,⟨Z3181,(R (R Z7815 u104 104) u119 119),Z3181,Z3181⟩,Z5021⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5354,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,Z6773,Z1134,Z1134⟩,⟨Z2443,Z7408,Z2443,Z2443⟩,Z3489⟩,⟨⟨(R u74 Z499 74),Z5789,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1384 91),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2677,(R (R Z7541 u104 104) u111 111),Z2677,Z2677⟩,Z3875⟩,⟨⟨Z713,(R Z6160 u71 71),Z713,Z713⟩,⟨Z1548,Z6998,Z1548,Z1548⟩,⟨(R u121 Z2939 121),(R (R Z7662 u104 104) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z6439 u21 21) u85 85),Z930,Z930⟩,⟨Z1860,(R (R Z7135 u71 71) u119 119),Z1860,Z1860⟩,⟨Z3219,(R (R Z7848 u111 111) u119 119),Z3219,Z3219⟩,Z5085⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5431,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1170 u21 21),(R Z6801 u111 111),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2485 u104 104) u111 111),Z7430,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3603⟩,⟨⟨Z565,Z5856,Z565,Z565⟩,⟨(R u91 Z1423 91),(R Z6924 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u56 Z2764 56),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R Z771 u71 71),Z6283,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1591 91),Z7031,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2977 121),(R Z7695 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z6488 u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2163 74),Z7301,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3277,(R Z5105 u36 36)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5493,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1232,Z6823,Z1232,Z1232⟩,⟨Z2571,Z7476,Z2571,Z2571⟩,Z3691⟩,⟨⟨Z644,(R Z6022 u119 119),Z644,Z644⟩,⟨(R Z1498 u85 85),(R Z6944 u119 119),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2824,(R (R Z7591 u21 21) u85 85),Z2824,Z2824⟩,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z810,Z6359,Z810,Z810⟩,⟨Z1642,(R Z7071 u71 71),Z1642,Z1642⟩,⟨Z3100,(R Z7762 u111 111),Z3100,Z3100⟩,(R (R Z4875 u8 8) u72 72)⟩,⟨⟨Z1021,(R Z6564 u119 119),Z1021,Z1021⟩,⟨(R u37 Z2291 37),Z7333,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3316 u120 120),Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,Z6728,Z1106,Z1106⟩,⟨Z2389,Z7384,Z2389,Z2389⟩,Z3390⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5705,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u74 Z1350 74),Z6873,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2642 u119 119),(R Z7504 u104 104),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3829⟩,⟨⟨Z701,Z6092,Z701,Z701⟩,⟨Z1521,(R Z6974 u104 104),Z1521,Z1521⟩,⟨(R u56 Z2879 56),(R (R (R Z7628 u21 21) u85 85) u119 119),(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z901,(R (R (R Z6420 u21 21) u85 85) u104 104),Z901,Z901⟩,⟨(R Z1737 u38 38),(R Z7108 u71 71),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z3199,(R Z7834 u111 111),Z3199,Z3199⟩,Z5033⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5377 u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1138,Z6782,Z1138,Z1138⟩,⟨(R u44 Z2447 44),(R (R Z7412 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3510⟩,⟨⟨(R u74 Z507 74),Z5805,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1389 91),(R Z6895 u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2693,(R Z7545 u104 104),Z2693,Z2693⟩,Z3880⟩,⟨⟨Z717,(R (R Z6244 u21 21) u85 85),Z717,Z717⟩,⟨Z1553,(R Z7012 u104 104),Z1553,Z1553⟩,⟨(R u121 Z2944 121),(R Z7673 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z934,(R (R (R Z6443 u21 21) u85 85) u119 119),Z934,Z934⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z7160 u71 71),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R Z3260 u111 111),Z5089⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5452,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R Z6806 u21 21) u85 85),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨(R u57 Z2497 57),Z7440,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3620⟩,⟨⟨(R u74 Z592 74),(R Z5922 u104 104),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1427 91),Z6929,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2778 u38 38),(R (R Z7575 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R Z6319 u104 104),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1603,Z7035,Z1603,Z1603⟩,⟨(R u121 Z2981 121),(R Z7724 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z985,Z6512,Z985,Z985⟩,⟨(R u44 Z2226 44),Z7309,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u56 Z3282 56),Z5113⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5584,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6833,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2579,(R Z7484 u119 119),Z2579,Z2579⟩,Z3742⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6040,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1502,Z6953,Z1502,Z1502⟩,⟨(R u56 Z2863 56),(R (R (R Z7595 u21 21) u85 85) u119 119),(R u56 Z2863 56),(R u56 Z2863 56)⟩,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z822,(R Z6382 u111 111),Z822,Z822⟩,⟨Z1648,(R (R Z7080 u71 71) u119 119),Z1648,Z1648⟩,⟨(R u57 Z3106 57),(R (R Z7803 u104 104) u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z1027,(R Z6627 u104 104),Z1027,Z1027⟩,⟨Z2342,Z7340,Z2342,Z2342⟩,Z3339,Z5171⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5279,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1110,(R (R (R Z6735 u21 21) u71 71) u85 85),Z1110,Z1110⟩,⟨Z2435,Z7392,Z2435,Z2435⟩,Z3443⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5735,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1368 27),Z6878,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2651,(R Z7510 u119 119),Z2651,Z2651⟩,Z3859⟩,⟨⟨Z705,(R (R (R Z6117 u21 21) u71 71) u85 85),Z705,Z705⟩,⟨Z1531,Z6979,Z1531,Z1531⟩,⟨(R u121 Z2930 121),Z7640,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z914,(R (R (R Z6429 u21 21) u85 85) u111 111),Z914,Z914⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z7115 u71 71),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z3203,(R Z7838 u119 119),Z3203,Z3203⟩,Z5066⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5389,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1142 u85 85),Z6790,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2451,(R (R Z7419 u21 21) u85 85),Z2451,Z2451⟩,Z3550⟩,⟨⟨(R u74 Z511 74),Z5815,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1393 91),(R (R Z6899 u71 71) u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2698 u120 120),Z7556,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3884⟩,⟨⟨Z729,Z6254,Z729,Z729⟩,⟨(R u27 Z1566 27),Z7023,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2951 57),(R Z7678 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R Z6474 u111 111),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7167 u71 71),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3265,Z5093⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5474,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1206,(R (R Z6812 u21 21) u85 85),Z1206,Z1206⟩,⟨(R (R Z2537 u97 97) u117 117),Z7447,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3637⟩,⟨⟨(R u74 Z603 74),Z5966,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1469 u21 21),(R (R Z6933 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z7580 u21 21) u85 85) u104 104),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z781,Z6337,Z781,Z781⟩,⟨Z1622,(R Z7056 u71 71),Z1622,Z1622⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7744 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨Z1002,Z6521,Z1002,Z1002⟩,⟨(R u44 Z2233 44),(R (R Z7320 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3302,Z5132⟩⟩,⟨⟨⟨Z264,(R Z5610 u36 36),Z264,Z264⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6840 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2584,(R (R Z7489 u21 21) u85 85),Z2584,Z2584⟩,Z3749⟩,⟨⟨Z674,(R (R Z6052 u21 21) u85 85),Z674,Z674⟩,⟨Z1506,(R Z6957 u119 119),Z1506,Z1506⟩,⟨(R u56 Z2867 56),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z6392,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1652,(R (R Z7093 u71 71) u119 119),Z1652,Z1652⟩,⟨(R u121 Z3138 121),(R Z7807 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z1031,Z6660,Z1031,Z1031⟩,⟨(R Z2351 u38 38),Z7350,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3353,Z5177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5184,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1036,(R Z6694 u119 119),Z1036,Z1036⟩,⟨Z2371,(R Z7360 u119 119),Z2371,Z2371⟩,Z3376⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5674,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6859 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2590,(R (R (R Z7496 u21 21) u85 85) u111 111),Z2590,Z2590⟩,Z3776⟩,⟨⟨Z685,Z6078,Z685,Z685⟩,⟨Z1511,(R (R Z6965 u21 21) u85 85),Z1511,Z1511⟩,⟨(R u56 Z2872 56),(R (R Z7619 u21 21) u85 85),(R u56 Z2872 56),(R u56 Z2872 56)⟩,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u65 Z872 65),(R (R Z6405 u21 21) u85 85),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1657,(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),Z1657,Z1657⟩,⟨Z3178,(R Z7812 u104 104),Z3178,Z3178⟩,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R (R Z6766 u21 21) u85 85),Z1115,Z1115⟩,⟨(R u44 Z2440 44),Z7401,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3470⟩,⟨⟨(R u74 Z488 74),(R Z5774 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1381 91),(R Z6883 u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u56 Z2660 56),(R Z7526 u111 111),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3868⟩,⟨⟨(R u74 Z710 74),(R Z6146 u71 71),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1542,(R Z6993 u104 104),Z1542,Z1542⟩,⟨(R u121 Z2935 121),Z7649,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z927,(R (R Z6436 u21 21) u85 85),Z927,Z927⟩,⟨(R u99 Z1847 99),(R (R Z7126 u71 71) u119 119),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z3209,(R (R Z7844 u111 111) u119 119),Z3209,Z3209⟩,(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5410,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z6795,Z1148,Z1148⟩,⟨Z2477,(R Z7426 u104 104),Z2477,Z2477⟩,Z3589⟩,⟨⟨(R u91 Z550 91),Z5851,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z6920,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u56 Z2754 56),(R Z7566 u119 119),(R u56 Z2754 56),(R u56 Z2754 56)⟩,(R Z4515 u36 36)⟩,⟨⟨Z744,Z6280,Z744,Z744⟩,⟨(R u91 Z1585 91),(R Z7028 u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2974 121),(R Z7685 u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z6483,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u74 Z2152 74),Z7293,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u56 Z3272 56),Z5100⟩⟩,⟨⟨⟨Z187,Z5481,Z187,Z187⟩,⟨(R Z1222 u8 8),(R (R Z6817 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2561,(R (R Z7466 u104 104) u119 119),Z2561,Z2561⟩,Z3670⟩,⟨⟨Z619,(R Z6000 u104 104),Z619,Z619⟩,⟨Z1483,Z6940,Z1483,Z1483⟩,⟨(R u56 Z2811 56),(R (R (R Z7586 u21 21) u85 85) u119 119),(R u56 Z2811 56),(R u56 Z2811 56)⟩,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),(R (R Z6350 u21 21) u85 85),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1636,(R (R Z7066 u71 71) u119 119),Z1636,Z1636⟩,⟨(R u44 Z3069 44),(R Z7757 u119 119),(R u44 Z3069 44),(R u44 Z3069 44)⟩,(R (R Z4870 u8 8) u72 72)⟩,⟨⟨Z1014,Z6548,Z1014,Z1014⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7328 u21 21) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z3312 u120 120),(R Z5151 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1040,(R Z6712 u119 119),Z1040,Z1040⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7374 u104 104),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3384⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5691,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1344,Z6870,Z1344,Z1344⟩,⟨Z2616,(R (R Z7500 u21 21) u85 85),Z2616,Z2616⟩,Z3813⟩,⟨⟨(R Z694 u10 10),Z6088,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1515,(R (R (R Z6969 u21 21) u85 85) u119 119),Z1515,Z1515⟩,⟨(R u56 Z2876 56),(R (R (R Z7624 u21 21) u85 85) u111 111),(R u56 Z2876 56),(R u56 Z2876 56)⟩,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z890,(R (R Z6412 u21 21) u85 85),Z890,Z890⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7104 u21 21) u71 71) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z3192,(R Z7816 u104 104),Z3192,Z3192⟩,Z5022⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5361,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1135,Z6775,Z1135,Z1135⟩,⟨Z2444,(R Z7409 u119 119),Z2444,Z2444⟩,Z3495⟩,⟨⟨(R u74 Z501 74),Z5793,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1385 91),(R Z6889 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2681,(R Z7542 u104 104),Z2681,Z2681⟩,Z3876⟩,⟨⟨(R u74 Z714 74),(R (R Z6164 u71 71) u119 119),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1550,(R Z6999 u119 119),Z1550,Z1550⟩,⟨(R u121 Z2940 121),(R Z7663 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z931,(R (R Z6440 u21 21) u85 85),Z931,Z931⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R Z7150 u71 71) u104 104) u119 119),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z3233,(R Z7849 u119 119),Z3233,Z3233⟩,Z5086⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5432,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z6803,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),Z7431,(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3613⟩,⟨⟨(R u44 Z574 44),Z5866,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1424 91),Z6926,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u56 Z2766 56),(R (R Z7572 u21 21) u85 85),(R u56 Z2766 56),(R u56 Z2766 56)⟩,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R Z6297 u21 21) u85 85),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨(R u91 Z1592 91),(R Z7032 u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2978 121),Z7719,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z979 91),Z6490,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2164 u108 108),Z7303,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u56 Z3278 56),Z5108⟩⟩,⟨⟨⟨Z191,Z5508,Z191,Z191⟩,⟨Z1238,Z6825,Z1238,Z1238⟩,⟨Z2573,(R Z7477 u119 119),Z2573,Z2573⟩,Z3692⟩,⟨⟨Z656,(R Z6023 u119 119),Z656,Z656⟩,⟨(R Z1499 u85 85),(R (R Z6946 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u56 Z2860 56),(R (R (R Z7592 u21 21) u85 85) u111 111),(R u56 Z2860 56),(R u56 Z2860 56)⟩,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z813,(R Z6369 u104 104),Z813,Z813⟩,⟨Z1643,(R (R Z7074 u71 71) u104 104),Z1643,Z1643⟩,⟨(R Z3101 u108 108),(R Z7764 u119 119),(R Z3101 u108 108),(R Z3101 u108 108)⟩,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z1022,(R Z6605 u104 104),Z1022,Z1022⟩,⟨Z2329,Z7337,Z2329,Z2329⟩,Z3317,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5221,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z6729 u119 119),Z1107,Z1107⟩,⟨Z2392,Z7385,Z2392,Z2392⟩,Z3401⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5707,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u74 Z1353 74),(R Z6875 u111 111),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2647,Z7506,Z2647,Z2647⟩,Z3830⟩,⟨⟨(R u74 Z702 74),(R Z6095 u119 119),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1525,Z6976,Z1525,Z1525⟩,⟨(R u56 Z2881 56),(R (R Z7629 u21 21) u85 85),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z904,(R (R Z6425 u21 21) u85 85),Z904,Z904⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z7112 u71 71),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z3200,(R (R Z7835 u111 111) u119 119),Z3200,Z3200⟩,Z5039⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5379 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R Z6785 u104 104),Z1139,Z1139⟩,⟨(R u44 Z2448 44),(R (R Z7413 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3512⟩,⟨⟨(R u74 Z508 74),Z5808,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1390 91),(R (R Z6896 u71 71) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2694 u120 120),Z7553,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3881⟩,⟨⟨Z724,Z6248,Z724,Z724⟩,⟨(R u27 Z1558 27),(R (R Z7014 u104 104) u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2945 121),Z7674,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z935,(R (R Z6445 u21 21) u85 85),Z935,Z935⟩,⟨(R u57 Z2074 57),(R (R Z7161 u71 71) u119 119),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R Z3262 u111 111) u119 119),Z5090⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5457,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1201,(R (R Z6807 u21 21) u85 85),Z1201,Z1201⟩,⟨(R u121 Z2516 121),Z7441,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3632⟩,⟨⟨(R u74 Z593 74),Z5954,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1428 91),(R Z6930 u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2797,(R (R (R Z7576 u21 21) u85 85) u119 119),Z2797,Z2797⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z6325,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z1606,(R Z7036 u119 119),Z1606,Z1606⟩,⟨(R u121 Z2982 121),(R Z7728 u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z989,Z6517,Z989,Z989⟩,⟨(R u44 Z2227 44),(R Z7312 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u56 Z3284 56),(R Z5128 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5586,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6835,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2580,Z7485,Z2580,Z2580⟩,Z3743⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6044,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1503,(R Z6954 u111 111),Z1503,Z1503⟩,⟨(R u56 Z2864 56),(R (R Z7596 u21 21) u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z6389,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,(R (R (R Z7082 u21 21) u71 71) u85 85),Z1649,Z1649⟩,⟨(R u57 Z3112 57),(R Z7804 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z1028,(R Z6628 u104 104),Z1028,Z1028⟩,⟨Z2345,(R Z7341 u119 119),Z2345,Z2345⟩,Z3341,Z5172⟩⟩⟩,⟨⟨⟨⟨Z35,Z5282,Z35,Z35⟩,⟨Z1111,(R Z6744 u71 71),Z1111,Z1111⟩,⟨(R u44 Z2436 44),(R Z7393 u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3446⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5736,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1377 27),(R Z6879 u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u56 Z2652 56),Z7516,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3860⟩,⟨⟨Z706,(R (R (R Z6118 u21 21) u71 71) u85 85),Z706,Z706⟩,⟨Z1533,(R Z6980 u119 119),Z1533,Z1533⟩,⟨(R u121 Z2931 121),(R Z7644 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨Z918,(R (R (R Z6432 u21 21) u85 85) u111 111),Z918,Z918⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z7116 u71 71) u119 119),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z3204,Z7839,Z3204,Z3204⟩,Z5067⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5401,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u85 85),(R Z6791 u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2452 44),(R (R Z7420 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3570⟩,⟨⟨(R u27 Z518 27),Z5816,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R Z6900 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2699 u120 120),(R Z7558 u111 111),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3886⟩,⟨⟨Z733,(R Z6261 u104 104),Z733,Z733⟩,⟨(R u27 Z1570 27),Z7024,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2952 57),(R Z7679 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z6477,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2117,(R (R Z7168 u71 71) u119 119),Z2117,Z2117⟩,(R u56 Z3266 56),Z5095⟩⟩,⟨⟨⟨Z175,Z5476,Z175,Z175⟩,⟨(R u56 Z1208 56),(R (R (R Z6813 u21 21) u85 85) u111 111),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2541,(R Z7448 u111 111),Z2541,Z2541⟩,Z3639⟩,⟨⟨(R u74 Z605 74),(R (R Z5977 u21 21) u85 85),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1470,Z6934,Z1470,Z1470⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z7582 u21 21) u85 85),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z784,Z6339,Z784,Z784⟩,⟨Z1626,(R Z7057 u71 71),Z1626,Z1626⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7745 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z1003,Z6522,Z1003,Z1003⟩,⟨(R u44 Z2235 44),(R (R Z7321 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3303,Z5135⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5636,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6844,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2585,(R (R Z7490 u21 21) u85 85),Z2585,Z2585⟩,Z3750⟩,⟨⟨Z675,Z6056,Z675,Z675⟩,⟨Z1507,(R (R Z6959 u21 21) u85 85),Z1507,Z1507⟩,⟨(R u56 Z2868 56),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R Z6394 u119 119),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1653,(R Z7094 u71 71),Z1653,Z1653⟩,⟨(R u121 Z3144 121),(R (R Z7808 u104 104) u111 111),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z1032,(R Z6666 u119 119),Z1032,Z1032⟩,⟨(R Z2353 u38 38),(R Z7351 u119 119),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3359,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22166 ok22166)
