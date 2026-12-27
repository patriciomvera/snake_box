import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s20455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061568046) (lf 57349) (lf 57349)) (node (lf 97318524477583) (lf 693631312992616460) (lf 97318524477583) (lf 97318524477583)) (lf 16711852185) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 123154631360608) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466535) (lf 738671708118220820) (lf 1466535) (lf 1466535)) (lf 15369789605) (lf 3178821)) (node (node (lf 1269787) (lf 9372062987713613070400) (lf 1269787) (lf 1269787)) (node (lf 106115557138605) (lf 1048646) (lf 106115557138605) (lf 106115557138605)) (lf 1144045712696787118) (lf 3252619)) (node (node (lf 99517413531813) (lf 974918) (lf 99517413531813) (lf 99517413531813)) (lf 1925325) (lf 16980599003) (lf 837755301926486044))) (node (node (node (lf 1204363) (lf 1135006071473012788) (lf 1204363) (lf 1204363)) (node (lf 106114751766673) (lf 738667310071709708) (lf 106114751766673) (lf 106114751766673)) (lf 14698569883) (lf 3473683)) (node (node (lf 96766755192972) (lf 136348770959472) (lf 96766755192972) (lf 96766755192972)) (node (lf 8120639529) (lf 10335420442) (lf 8120639529) (lf 8120639529)) (lf 2040039) (lf 3178833)) (node (node (lf 1946378261) (lf 2023432) (lf 1946378261) (lf 1946378261)) (node (lf 8523358271) (lf 90165322743844) (lf 8523358271) (lf 8523358271)) (lf 2007251) (lf 107212853870620)) (node (node (lf 31338833158153) (lf 1048695) (lf 31338833158153) (lf 31338833158153)) (lf 6376005711) (lf 139104664527037) (lf 1134992877333479452))) (node (node (node (lf 4630683653) (lf 1144016569262653498) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 666610818766503950) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 3309861)) (node (node (lf 29139004465171) (lf 94567664582700) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844221082) (lf 11006410788) (lf 855787295844221082) (lf 855787295844221082)) (lf 15906726115) (lf 3293533)) (node (node (lf 103364630315148) (lf 16577052686) (lf 103364630315148) (lf 103364630315148)) (node (lf 11806492703664705601592) (lf 129749620490308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852433461) (lf 136349106659448)) (node (node (lf 1342130966160048162) (lf 9932275720) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 184725470445649) (lf 1148553160883421374) (lf 878296496611885096))) (node (node (node (lf 91269532598407) (lf 1144021520621748288) (lf 91269532598407) (lf 91269532598407)) (node (lf 9002839869819446395028) (lf 84672327663636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338129) (lf 3359031)) (node (node (lf 5838675991) (lf 9371783744745506291740) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 12617039932) (lf 35738221977629) (lf 35738221977629)) (lf 1135037413930598572) (lf 3539303)) (node (node (lf 8191210140077751713934) (lf 11006271524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1459221260487139394) (lf 974935) (lf 1026904287253135384)) (node (node (lf 130304007577765) (lf 5369282568) (lf 130304007577765) (lf 130304007577765)) (lf 1761367) (lf 70926889525313) (lf 878307491996762156)))) (node (node (node (node (lf 548883) (lf 864790093830291508) (lf 548883) (lf 548883)) (node (lf 131403519221903) (lf 11812306956) (lf 131403519221903) (lf 131403519221903)) (lf 2039961) (lf 3178765)) (node (node (lf 25840603750407) (lf 1135030260728823904) (lf 25840603750407) (lf 25840603750407)) (node (lf 2023615) (lf 8707709960891962720276) (lf 2023615) (lf 2023615)) (lf 1099008066820260004) (lf 3293509)) (node (node (lf 10404224882845128286226) (lf 1144037459111051360) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472877) (lf 1048656) (lf 139101174472877) (lf 139101174472877)) (lf 70926084202577) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 974928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1925327) (lf 17114816699) (lf 954848892238331932))) (node (node (node (lf 1597587) (lf 864793392365174842) (lf 1597587) (lf 1597587)) (node (lf 864788446912544912) (lf 846753704350023692) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510305309) (lf 3424537)) (node (node (lf 1204243) (lf 139647305891952) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 10335813658) (lf 16711622837) (lf 16711622837)) (lf 1876137) (lf 3293521)) (node (node (lf 33537050976269) (lf 9395658764) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575611) (lf 90168544067620) (lf 12953575611) (lf 12953575611)) (lf 2056371) (lf 107214061830190)) (node (node (lf 97318121824421) (lf 16576544836) (lf 97318121824421) (lf 97318121824421)) (lf 7449731143) (lf 139105000063164) (lf 810734803673841694))) (node (node (node (lf 11074183301) (lf 963875882702389312) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 11812323342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 69825498701855) (lf 3457321)) (node (node (lf 46732801187861) (lf 1026922979286351930) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078618) (lf 129753378816036) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1941613) (lf 3318163)) (node (node (lf 87421577519247) (lf 9933086740) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171377) (lf 130849266335814) (lf 106115557171377) (lf 106115557171377)) (lf 16712114389) (lf 139647641542782)) (node (node (lf 4094009381) (lf 11006148616) (lf 4094009381) (lf 4094009381)) (lf 6107619411) (lf 70927023841377) (lf 878307491728326696))) (node (node (node (lf 1155211) (lf 116561319690324) (lf 1155211) (lf 1155211)) (node (lf 516147) (lf 8707556838504631844884) (lf 516147) (lf 516147)) (lf 1843422) (lf 3506487)) (node (node (lf 10671562903) (lf 8264979109117012951084) (lf 10671562903) (lf 10671562903)) (node (lf 95509714830349899919622172) (lf 130854501072956) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1135037413527748780) (lf 3309933)) (node (node (lf 811043) (lf 1466544) (lf 811043) (lf 811043)) (lf 12027736550504854511682) (lf 2023639) (lf 1134990678310223896)) (node (node (lf 103915460010125) (lf 130850474541064) (lf 103915460010125) (lf 103915460010125)) (lf 1108007568553951382) (lf 70926620958785) (lf 1026927928967725100)))) (node (node (node (node (lf 1138821) (lf 1008905281906409524) (lf 1138821) (lf 1138821)) (node (lf 97318524526761) (lf 9395896332) (lf 97318524526761) (lf 97318524526761)) (lf 745555) (lf 3293453)) (node (node (lf 96217938927759) (lf 125353654616164) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 1062930883168305172) (lf 1515577) (lf 1515577)) (lf 61029808136231) (lf 3227975)) (node (node (lf 102815008792731) (lf 1135043453861691504) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905971869) (lf 15838740588) (lf 139100905971869) (lf 139100905971869)) (lf 958515) (lf 3219847)) (node (node (lf 3154452519) (lf 15839158380) (lf 3154452519) (lf 3154452519)) (lf 1925339) (lf 2072701) (lf 1008913529384468508))) (node (node (node (lf 872488965) (lf 1008913531397734458) (lf 872488965) (lf 872488965)) (node (lf 434227) (lf 1071933684510654476) (lf 434227) (lf 434227)) (lf 8389402653) (lf 3162395)) (node (node (lf 10134659219) (lf 1144050654123114616) (lf 10134659219) (lf 10134659219)) (node (lf 9150449853405299277976) (lf 96767358566426) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7449976939) (lf 3424599)) (node (node (lf 86322065875085) (lf 846753699786547212) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 11812208710) (lf 12819325103) (lf 12819325103)) (lf 2007157) (lf 107215269789760)) (node (node (lf 11879653541) (lf 16576544838) (lf 11879653541) (lf 11879653541)) (lf 7449731087) (lf 70927023726687) (lf 1008913529518686238))) (node (node (node (lf 2617319431) (lf 1026927930309902400) (lf 2617319431) (lf 2617319431)) (node (lf 101716973625493) (lf 9530114062) (lf 101716973625493) (lf 101716973625493)) (lf 140202833862871) (lf 3244331)) (node (node (lf 6641530511650192507012) (lf 1144037460319125600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026781) (lf 1441860) (lf 35738222026781) (lf 35738222026781)) (lf 68727060930605) (lf 3391845)) (node (node (lf 122608365592731) (lf 98416223453204) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624272048) (lf 1062971565098647632) (lf 106115624272048) (lf 106115624272048)) (lf 16980549813) (lf 756688309610414104)) (node (node (lf 7315365933) (lf 573448) (lf 7315365933) (lf 7315365933)) (lf 1744981) (lf 70927023808577) (lf 92368305782824))) (node (node (node (lf 147336437276676) (lf 1008923977362178134) (lf 147336437276676) (lf 147336437276676)) (node (lf 974871) (lf 9932668948) (lf 974871) (lf 974871)) (lf 1876069) (lf 3178813)) (node (node (lf 7895918115861830975622) (lf 1008911877164236864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187757) (lf 14898937924) (lf 106115557187757) (lf 106115557187757)) (lf 69826572574823) (lf 3457393)) (node (node (lf 55528088969251) (lf 12617441340) (lf 55528088969251) (lf 55528088969251)) (lf 745551) (lf 1693423836756623416) (lf 756690508633669660)) (node (node (lf 1062952877763625100) (lf 81373255860236) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16711950551) (lf 3195139) (lf 1116999921515298860)))) (node (node (node (node (lf 1138823) (lf 98965375549492) (lf 1138823) (lf 1138823)) (node (lf 97318524493969) (lf 9396289548) (lf 97318524493969) (lf 97318524493969)) (lf 6376087579) (lf 3244303)) (node (node (lf 7600842271574581174410) (lf 1135032459752079460) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4362543145) (lf 11812421658) (lf 4362543145) (lf 4362543145)) (lf 1108016365720846502) (lf 3195211)) (node (node (lf 8043618172539877081226) (lf 2023475) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298010295745849426076) (lf 846766894463025188) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 679987) (lf 3309953)) (node (node (lf 11745419427) (lf 15973376110) (lf 11745419427) (lf 11745419427)) (lf 15906480269) (lf 70926889492541) (lf 85771236016156))) (node (node (node (lf 1409392645) (lf 1116994971498381370) (lf 1409392645) (lf 1409392645)) (node (lf 1482931) (lf 1062926486464200716) (lf 1482931) (lf 1482931)) (lf 1567320846489042972) (lf 3440927)) (node (node (lf 14161240211) (lf 774704907478728732) (lf 14161240211) (lf 14161240211)) (node (lf 4228341787) (lf 1062934181703188506) (lf 4228341787) (lf 4228341787)) (lf 909419) (lf 3178845)) (node (node (lf 86321998758028) (lf 666610818162524174) (lf 86321998758028) (lf 86321998758028)) (node (lf 17114325167) (lf 1062952873400778812) (lf 17114325167) (lf 17114325167)) (lf 8121131061) (lf 123158389719136)) (node (node (lf 7181033517) (lf 9529573384) (lf 7181033517) (lf 7181033517)) (lf 1513271053890756686) (lf 140203773386943) (lf 1116999920575774750))) (node (node (node (lf 4764852231) (lf 1116999922857476160) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 6936714440123032567822) (lf 134702322458773) (lf 134702322458773)) (lf 8265145767599913156766) (lf 3375413)) (node (node (lf 7822230220957683957892) (lf 774704905331245084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860085) (lf 15839133804) (lf 68723570860085) (lf 68723570860085)) (lf 13429788191944845590572) (lf 3408231)) (node (node (lf 999886538786652302) (lf 12013748250) (lf 999886538786652302) (lf 999886538786652302)) (lf 581699) (lf 9298276040562678857908) (lf 864774700667502616)) (node (node (lf 59926403915789) (lf 15972810760) (lf 59926403915789) (lf 59926403915789)) (lf 5704818709) (lf 70926889590897) (lf 1135014319756378152))) (node (node (node (lf 95118293082253) (lf 1135024763170685014) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515687) (lf 129752305074196) (lf 1515687) (lf 1515687)) (lf 64328745918501) (lf 3375425)) (node (node (lf 1261038683667218452) (lf 1116998268758130752) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021045) (lf 655430) (lf 139100906021045) (lf 139100906021045)) (lf 140203773255855) (lf 3424627)) (node (node (lf 55528894341157) (lf 974916) (lf 55528894341157) (lf 55528894341157)) (lf 1486246157188972610) (lf 8389615707) (lf 783712106397941788)) (node (node (lf 7449468943) (lf 666609716033650700) (lf 7449468943) (lf 7449468943)) (lf 1843413) (lf 3326211) (lf 864786795295408174))))) (node (node (node (node (node (lf 155655) (lf 1116999921649516590) (lf 155655) (lf 155655)) (node (lf 131403519221927) (lf 693631313797922828) (lf 131403519221927) (lf 131403519221927)) (lf 2040033) (lf 3211529)) (node (node (lf 7527046286980976582794) (lf 123158389456992) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466519) (lf 8707601874500905631764) (lf 1466519) (lf 1466519)) (lf 16443613413) (lf 3195205)) (node (node (lf 32437673631771) (lf 9372081002112122585152) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138589) (lf 14898937936) (lf 106115557138589) (lf 106115557138589)) (lf 1144045712428351662) (lf 3375481)) (node (node (lf 125906229469349) (lf 2023494) (lf 125906229469349) (lf 125906229469349)) (lf 1679499) (lf 16980598971) (lf 878304192388087836))) (node (node (node (lf 1335435) (lf 1135014320561684532) (lf 1335435) (lf 1335435)) (node (lf 106114751733905) (lf 738667313292935180) (lf 106114751733905) (lf 106114751733905)) (lf 16846119067) (lf 3227925)) (node (node (lf 96766755192972) (lf 136352529055856) (lf 96766755192972) (lf 96766755192972)) (node (lf 8120639513) (lf 122056126218266) (lf 8120639513) (lf 8120639513)) (lf 1892521) (lf 3211601)) (node (node (lf 33537051025421) (lf 12013142024) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 1062939679261229092) (lf 4228341807) (lf 4228341807)) (lf 2007219) (lf 107212988088350)) (node (node (lf 10920724715757726105608) (lf 846766897885577252) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7449747535) (lf 139105000128748) (lf 1135014318951071772))) (node (node (node (lf 4630814725) (lf 1144021520219095098) (lf 4630814725) (lf 4630814725)) (node (lf 33538930286613) (lf 84671925010446) (lf 33538930286613) (lf 33538930286613)) (lf 53332690034719) (lf 3375401)) (node (node (lf 29139004497941) (lf 1144008873016803372) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065261234) (lf 11006427172) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16846266603) (lf 3342685)) (node (node (lf 1302559) (lf 78073916481550) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 130849266335812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 112434676557187076642734132) (lf 136352529252472)) (node (node (lf 1342130966965354530) (lf 81369229328392) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 5839167571) (lf 9408965512754617893054) (lf 810740301231980584))) (node (node (node (lf 22541666164743) (lf 1008922877850550356) (lf 22541666164743) (lf 22541666164743)) (node (lf 9002857884217955877012) (lf 792718206744870932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8657838175) (lf 3408183)) (node (node (lf 5838659603) (lf 8264952087519248678956) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311925) (lf 12617121852) (lf 68723839311925) (lf 68723839311925)) (lf 1067481769849749676) (lf 3178861)) (node (node (lf 1335331) (lf 12013830180) (lf 1335331) (lf 1335331)) (lf 1459212463387459588) (lf 2040055) (lf 83572212760600)) (node (node (lf 103915728511117) (lf 8590508040) (lf 103915728511117) (lf 103915728511117)) (lf 12618104422856248672278) (lf 70926889394241) (lf 1008900883859898412)))) (node (node (node (node (lf 548899) (lf 878307492533633076) (lf 548899) (lf 548899)) (node (lf 131403384938639) (lf 103363488743436) (lf 131403384938639) (lf 131403384938639)) (lf 1117015867253227672) (lf 3195149)) (node (node (lf 43433863667727) (lf 1135030264486920288) (lf 43433863667727) (lf 43433863667727)) (node (lf 1368215) (lf 81369229721620) (lf 1368215) (lf 1368215)) (lf 1892455) (lf 3342661)) (node (node (lf 10404368998033204142098) (lf 9298276029010826690656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472861) (lf 129757271130206) (lf 139101174472861) (lf 139101174472861)) (lf 70926084186193) (lf 3473785)) (node (node (lf 8412526037914533249156) (lf 2023504) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1695883) (lf 16846250171) (lf 954870333855924252))) (node (node (node (lf 1597603) (lf 878307492936286266) (lf 1597603) (lf 1597603)) (node (lf 864788446912512144) (lf 76970512121868) (lf 864788446912512144) (lf 864788446912512144)) (lf 6107602973) (lf 3473689)) (node (node (lf 1812111379) (lf 139651063988336) (lf 1812111379) (lf 1812111379)) (node (lf 12953526441) (lf 6936714446720102334490) (lf 12953526441) (lf 12953526441)) (lf 2039977) (lf 3342673)) (node (node (lf 1946329101) (lf 12013633548) (lf 1946329101) (lf 1946329101)) (node (lf 12953575599) (lf 1062939680603734052) (lf 12953575599) (lf 12953575599)) (lf 1859795) (lf 107214464483380)) (node (node (lf 11342766245) (lf 135805658841156) (lf 11342766245) (lf 11342766245)) (lf 5302181903) (lf 1139548161054703804) (lf 864777999202385950))) (node (node (node (lf 1105927) (lf 1008911878976176192) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 103363622961166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 52232909938719) (lf 3506473)) (node (node (lf 83417800140907063963435012) (lf 1008911879311720512) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 130852890460196) (lf 1548349) (lf 1548349)) (lf 62129722712165) (lf 3342687)) (node (node (lf 122606218076311) (lf 16577101844) (lf 122606218076311) (lf 122606218076311)) (node (lf 869299194305118384) (lf 8590590022) (lf 869299194305118384) (lf 869299194305118384)) (lf 16712114357) (lf 139651064135806)) (node (node (lf 3020201997) (lf 1441800) (lf 3020201997) (lf 3020201997)) (lf 5839151123) (lf 70927023841345) (lf 1008898684836642856))) (node (node (node (lf 1171595) (lf 1117009265149542484) (lf 1171595) (lf 1171595)) (node (lf 417831) (lf 90169885884436) (lf 417831) (lf 417831)) (lf 6913040483) (lf 3522871)) (node (node (lf 10671546515) (lf 1008900882047959084) (lf 10671546515) (lf 10671546515)) (node (lf 95509714816837451367415836) (lf 12617515068) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1957999) (lf 3285391)) (node (node (lf 11208532131) (lf 1441911) (lf 11208532131) (lf 11208532131)) (lf 12027664488512300269574) (lf 2039929) (lf 1135014318682636312)) (node (node (lf 130303739076749) (lf 78074720927756) (lf 130303739076749) (lf 130303739076749)) (lf 15101255893) (lf 70926084087873) (lf 94567329038380)))) (node (node (node (node (lf 1204357) (lf 1008913530995081268) (lf 1204357) (lf 1204357)) (node (lf 106114751783085) (lf 122055186694156) (lf 106114751783085) (lf 106114751783085)) (lf 1007707) (lf 3326221)) (node (node (lf 6420178585566483398790) (lf 125357412712548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362543157) (lf 81372451045396) (lf 4362543157) (lf 4362543157)) (lf 13208400242012121219110) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 1144050653250650224) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905906333) (lf 15972958318) (lf 139100905906333) (lf 139100905906333)) (lf 974947) (lf 3416479)) (node (node (lf 6912548903) (lf 15838666860) (lf 6912548903) (lf 6912548903)) (lf 1794187) (lf 70926889607277) (lf 1026906486276390940))) (node (node (node (lf 1409359877) (lf 1026922978950807610) (lf 1409359877) (lf 1409359877)) (node (lf 483379) (lf 999876089399083020) (lf 483379) (lf 483379)) (lf 8389304349) (lf 3244315)) (node (node (lf 10403094675) (lf 1144050657881211000) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 846761400931418138) (lf 1531963) (lf 1531963)) (lf 893035) (lf 3473751)) (node (node (lf 103914386186389) (lf 846753703746043916) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 130853695914094) (lf 12819325087) (lf 12819325087)) (lf 8389599349) (lf 116561319952468)) (node (node (lf 12416589993) (lf 135805658841168) (lf 12416589993) (lf 12416589993)) (lf 16040845519) (lf 115457138711701987074490430) (lf 1026907585788018718))) (node (node (node (lf 4764803079) (lf 105562445316160) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025301) (lf 129751902421006) (lf 134702591025301) (lf 134702591025301)) (lf 140202833862815) (lf 3309867)) (node (node (lf 7822122132367603810436) (lf 125353990160484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311931) (lf 1441862) (lf 68723839311931) (lf 68723839311931)) (lf 13429788193594314408036) (lf 3457381)) (node (node (lf 122606218043535) (lf 81371847065620) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115490054320) (lf 1071978764487606352) (lf 106115490054320) (lf 106115490054320)) (lf 16443547861) (lf 774702708119928856)) (node (node (lf 7315234829) (lf 655368) (lf 7315234829) (lf 7315234829)) (lf 5704933445) (lf 70927023743073) (lf 107213658914856))) (node (node (node (lf 147337511018500) (lf 1026938372113596502) (lf 147337511018500) (lf 147337511018500)) (node (lf 93696104730989123072213014) (lf 9932685332) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 59930162520133) (lf 3244349)) (node (node (lf 1253401) (lf 9150593972437638709312) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 15838576708) (lf 106115557187741) (lf 106115557187741)) (lf 62129856897071) (lf 3482023)) (node (node (lf 29140078370853) (lf 16577429564) (lf 29140078370853) (lf 29140078370853)) (lf 876623) (lf 2040053) (lf 878294296783290396)) (node (node (lf 1433647) (lf 6051198665889813790732) (lf 1433647) (lf 1433647)) (lf 15101255833) (lf 3227907) (lf 1135001673426501676)))) (node (node (node (node (lf 1204359) (lf 107214464221236) (lf 1204359) (lf 1204359)) (node (lf 106114751783057) (lf 792723703766220812) (lf 106114751783057) (lf 106114751783057)) (lf 14967070931) (lf 3326223)) (node (node (lf 7600842271574514024582) (lf 1135032463510175844) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543129) (lf 103364428267546) (lf 4362543129) (lf 4362543129)) (lf 16711999717) (lf 3260747)) (node (node (lf 1286173) (lf 1466487) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 846766894597242916) (lf 1564735) (lf 1564735)) (lf 111830139851395718072385586) (lf 125353654517827)) (node (node (lf 8486285992611741450374) (lf 15972884590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15839371404) (lf 8658067517) (lf 107212853608476))) (node (node (node (lf 2483134469) (lf 1116999922454822970) (lf 2483134469) (lf 2483134469)) (node (lf 1532083) (lf 81373390077966) (lf 1532083) (lf 1532083)) (lf 1567320846086340636) (lf 3490079)) (node (node (lf 1220629) (lf 1026906486611935260) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1062934183045595162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 876643) (lf 3195229)) (node (node (lf 103364630364308) (lf 9529876494) (lf 103364630364308) (lf 103364630364308)) (node (lf 17114325151) (lf 1071960072789737532) (lf 17114325151) (lf 17114325151)) (lf 8389566565) (lf 125353990381668)) (node (node (lf 7181017123) (lf 78070023307272) (lf 7181017123) (lf 7181017123)) (lf 184724396580942) (lf 1148555360443678942) (lf 1134993976845107230))) (node (node (node (lf 4765048839) (lf 1135012668542779456) (lf 4765048839) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 738668412804562958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9371954918371161129118) (lf 3391797)) (node (node (lf 7822230220957885309060) (lf 9297933718055750565916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064438813) (lf 15973351534) (lf 33539064438813) (lf 33539064438813)) (lf 13429788193594314358828) (lf 3424615)) (node (node (lf 999903581552459926) (lf 10335739930) (lf 999903581552459926) (lf 999903581552459926)) (lf 680003) (lf 991351) (lf 954846693215076376)) (node (node (lf 59927477723149) (lf 1048584) (lf 59927477723149) (lf 59927477723149)) (lf 14295916693) (lf 70926889590881) (lf 878300894926897196))) (node (node (node (lf 112711552966797) (lf 1144031966183538774) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515671) (lf 130851816718356) (lf 1515671) (lf 1515671)) (lf 59930162274341) (lf 3440961)) (node (node (lf 10268893333) (lf 1135012667536048192) (lf 10268893333) (lf 10268893333)) (node (lf 103916399599773) (lf 14898937926) (lf 103916399599773) (lf 103916399599773)) (lf 1144045712696983758) (lf 3473779)) (node (node (lf 88253503491431971867082756) (lf 2023492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1695949) (lf 8389615675) (lf 878297595318222876)) (node (node (lf 61026049777679) (lf 8707529812508821061644) (lf 61026049777679) (lf 61026049777679)) (lf 16711950549) (lf 3416479) (lf 1008913530592428078))))) (node (node (node (node (node (lf 286727) (lf 1135002772938129454) (lf 286727) (lf 286727)) (node (lf 105015240155279) (lf 693631317019148300) (lf 105015240155279) (lf 105015240155279)) (lf 1843353) (lf 3227913)) (node (node (lf 7527046286980775231620) (lf 1117015862219309152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564839) (lf 96766955913236) (lf 1564839) (lf 1564839)) (lf 15906676901) (lf 3227973)) (node (node (lf 32437673615379) (lf 1117015860944175200) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472885) (lf 15838576720) (lf 139101174472885) (lf 139101174472885)) (lf 70926084202605) (lf 3408249)) (node (node (lf 6641602578041397330052) (lf 655411) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1695939) (lf 17114816747) (lf 864776899690758172))) (node (node (node (lf 1597579) (lf 1144013270727770164) (lf 1597579) (lf 1597579)) (node (lf 864788446912544936) (lf 1062946278478807052) (lf 864788446912544936) (lf 864788446912544936)) (lf 6510305365) (lf 3375385)) (node (node (lf 11812348046) (lf 138547794247792) (lf 11812348046) (lf 11812348046)) (node (lf 12953526453) (lf 129752707727386) (lf 12953526453) (lf 12953526453)) (lf 2040037) (lf 3244369)) (node (node (lf 1946378253) (lf 8590352392) (lf 1946378253) (lf 1946378253)) (node (lf 4228341791) (lf 1071946878650187812) (lf 4228341791) (lf 4228341791)) (lf 2056419) (lf 107213659177000)) (node (node (lf 1333096278779019300) (lf 135800692441124) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 5436465167) (lf 1139548161054703804) (lf 1144000076588236828))) (node (node (node (lf 10000375941) (lf 954868683447631936) (lf 10000375941) (lf 10000375941)) (node (lf 33538661720085) (lf 693632416530776078) (lf 33538661720085) (lf 33538661720085)) (lf 69825498701911) (lf 3408169)) (node (node (lf 46731190542357) (lf 1008905282241953844) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 11006509092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943843) (lf 3211615)) (node (node (lf 52228882915343) (lf 9932529684) (lf 52228882915343) (lf 52228882915343)) (node (lf 1441222253865320504) (lf 1071986461069115460) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16980582645) (lf 138548129915004)) (node (node (lf 1342130966965370914) (lf 81372450553864) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 6107603027) (lf 70927023841401) (lf 878300894658461736))) (node (node (node (lf 1188963496369373188) (lf 1026937272601968724) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 466995) (lf 693635711039127572) (lf 466995) (lf 466995)) (lf 70925010329681) (lf 3424567)) (node (node (lf 5838725143) (lf 810742498443296812) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311901) (lf 122058407919676) (lf 68723839311901) (lf 68723839311901)) (lf 1135037413930401964) (lf 3195245)) (node (node (lf 303139) (lf 11006828580) (lf 303139) (lf 303139)) (lf 1459221259480481796) (lf 2089207) (lf 107212585173016)) (node (node (lf 130304812916909) (lf 8590589960) (lf 130304812916909) (lf 130304812916909)) (lf 14967038163) (lf 70926621089889) (lf 1008913530458210348)))) (node (node (node (node (lf 9518817198302440767492) (lf 954862086377865268) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 855780697969049742) (lf 9395798028) (lf 855780697969049742) (lf 855780697969049742)) (lf 1794139) (lf 3244301)) (node (node (lf 1216014782356905990) (lf 1144037459983581280) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 2023591) (lf 1062930883168206868) (lf 2023591) (lf 2023591)) (lf 61029808365639) (lf 3162439)) (node (node (lf 10404369013426501156891) (lf 9372063005305799114848) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103915996946589) (lf 14899216478) (lf 103915996946589) (lf 103915996946589)) (lf 1657395039200723052) (lf 3506553)) (node (node (lf 8412526040113556504708) (lf 14899634270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1794243) (lf 16846119099) (lf 963856091493089308))) (node (node (node (lf 7158066364012550996100) (lf 963872584167505978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864788446778294416) (lf 76971183210508) (lf 864788446778294416) (lf 864788446778294416)) (lf 8389402709) (lf 3490073)) (node (node (lf 1812127763) (lf 1135043454868357240) (lf 1812127763) (lf 1812127763)) (node (lf 12953526425) (lf 738675006653104154) (lf 12953526425) (lf 12953526425)) (lf 136354878750888) (lf 3359063)) (node (node (lf 4093878293) (lf 9396215820) (lf 4093878293) (lf 4093878293)) (node (lf 12953575583) (lf 103365904744508) (lf 12953575583) (lf 12953575583)) (lf 1859763) (lf 107214867136570)) (node (node (lf 11879653543) (lf 12013142086) (lf 11879653543) (lf 11879653543)) (lf 7449862223) (lf 139104597409980) (lf 963857191004717086))) (node (node (node (lf 1006706695) (lf 1008913531800387648) (lf 1006706695) (lf 1006706695)) (node (lf 93091568007182266614972436) (lf 9530015758) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 69825364418591) (lf 3162411)) (node (node (lf 99516339658901) (lf 123154966904928) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738222026805) (lf 11006902308) (lf 35738222026805) (lf 35738222026805)) (lf 68727060930661) (lf 3514795)) (node (node (lf 105014032031887) (lf 846758097833058324) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304824) (lf 1071978764487606342) (lf 106115624304824) (lf 106115624304824)) (lf 16980549861) (lf 702645114081869848)) (node (node (lf 7315234853) (lf 12616957960) (lf 7315234853) (lf 7315234853)) (lf 6107586579) (lf 70927023808625) (lf 1026913083346157608))) (node (node (node (lf 1269899) (lf 1135023667417153620) (lf 1269899) (lf 1269899)) (node (lf 417815) (lf 11812372500) (lf 417815) (lf 417815)) (lf 7181492323) (lf 3359035)) (node (node (lf 10671546503) (lf 9298167914032467279916) (lf 10671546503) (lf 10671546503)) (node (lf 95509714830349899516968988) (lf 573508) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 62129856929895) (lf 3375473)) (node (node (lf 15235063971) (lf 12616958003) (lf 15235063971) (lf 15235063971)) (lf 12027736546106338197510) (lf 13872528070710259515448) (lf 1143997877564981272)) (node (node (lf 130304812884109) (lf 639588117464072204) (lf 130304812884109) (lf 130304812884109)) (lf 16711868629) (lf 116061638510497148659695712) (lf 107213927350316)))) (node (node (node (node (lf 1335429) (lf 1026919680415924276) (lf 1335429) (lf 1335429)) (node (lf 97318524526737) (lf 129751768203276) (lf 97318524526737) (lf 97318524526737)) (lf 745499) (lf 3162383)) (node (node (lf 7600770206283894702214) (lf 1117018061242564708) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639449) (lf 1062930884510711828) (lf 3825639449) (lf 3825639449)) (lf 16040911075) (lf 3342663)) (node (node (lf 8043618172539944263818) (lf 1144052852273938544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084401006900703232156) (lf 96768029753380) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 811091) (lf 3359103)) (node (node (lf 6912598055) (lf 16577822828) (lf 6912598055) (lf 6912598055)) (lf 1925259) (lf 68727732019261) (lf 1026927927893983260))) (node (node (node (lf 2483101701) (lf 102263910432826) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 1062926485121794060) (lf 417827) (lf 417827)) (lf 1567320846489043028) (lf 3277083)) (node (node (lf 14161191059) (lf 1144052853146370172) (lf 14161191059) (lf 14161191059)) (node (lf 4228358203) (lf 1062934181703090202) (lf 4228358203) (lf 4228358203)) (lf 7449960547) (lf 3490135)) (node (node (lf 103914386186381) (lf 135799081828364) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 1062952873400762428) (lf 17114325179) (lf 17114325179)) (lf 8121131109) (lf 117660831580246)) (node (node (lf 828759099802173604) (lf 9395339272) (lf 828759099802173604) (lf 828759099802173604)) (lf 14966972559) (lf 140204578824415) (lf 86870747643934))) (node (node (node (lf 1543626759) (lf 107215269527616) (lf 1543626759) (lf 1543626759)) (node (lf 103915996881045) (lf 130851414065166) (lf 103915996881045) (lf 103915996881045)) (lf 140202699579551) (lf 3326251)) (node (node (lf 7822230220957885309074) (lf 1144039659342381156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504365) (lf 1441872) (lf 33539064504365) (lf 33539064504365)) (lf 13429734148749317144620) (lf 3539301)) (node (node (lf 122608365592719) (lf 135799618797588) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 129750962896976) (lf 1597507) (lf 1597507)) (lf 16443547829) (lf 810731505138958360)) (node (node (lf 33538124849165) (lf 14898937864) (lf 33538124849165) (lf 33538124849165)) (lf 46734814781461) (lf 70927023743041) (lf 1116999921246863400))) (node (node (node (lf 147337511141389) (lf 117657073221718) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515699) (lf 9932767252) (lf 1515699) (lf 1515699)) (lf 59930162520101) (lf 3309885)) (node (node (lf 13745439023113) (lf 9298167925027583557696) (lf 13745439023113) (lf 13745439023113)) (node (lf 139101174472891) (lf 15972810820) (lf 139101174472891) (lf 139101174472891)) (lf 140203773485231) (lf 3359091)) (node (node (lf 55528357437477) (lf 557107) (lf 55528357437477) (lf 55528357437477)) (lf 745539) (lf 2039993) (lf 774704907143184412)) (node (node (lf 3154436111) (lf 6936642381429482881036) (lf 3154436111) (lf 3154436111)) (lf 2040023) (lf 3252619) (lf 1135014320024813612)))) (node (node (node (node (lf 1335431) (lf 1116991672963498036) (lf 1335431) (lf 1335431)) (node (lf 106114751766697) (lf 6936714439023520940044) (lf 106114751766697) (lf 106114751766697)) (lf 16846151899) (lf 3358995)) (node (node (lf 97316511015053) (lf 1144039659006836836) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120705081) (lf 10335322138) (lf 8120705081) (lf 8120705081)) (lf 1892581) (lf 3293515)) (node (node (lf 15944730714125) (lf 417800) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 8707709969688055742500) (lf 4362592315) (lf 4362592315)) (lf 2056437) (lf 107212585435160)) (node (node (lf 1384489) (lf 1048627) (lf 1384489) (lf 1384489)) (lf 1695823) (lf 8389500989) (lf 1116978478823964700))) (node (node (node (lf 4630618117) (lf 1135009370007896122) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 666610814874189838) (lf 1466531) (lf 1466531)) (lf 1567320846488993820) (lf 3195173)) (node (node (lf 29138736029715) (lf 837761899331797032) (lf 29138736029715) (lf 29138736029715)) (node (lf 105016045559963) (lf 11812503588) (lf 105016045559963) (lf 105016045559963)) (lf 1007723) (lf 3244381)) (node (node (lf 103364630364300) (lf 12013649934) (lf 103364630364300) (lf 103364630364300)) (node (lf 1581121) (lf 103362683519036) (lf 1581121) (lf 1581121)) (lf 8389566517) (lf 9664815216)) (node (node (lf 7181033507) (lf 78070694395912) (lf 7181033507) (lf 7181033507)) (lf 184725470322766) (lf 1148555360443678910) (lf 1135014319085289502))) (node (node (node (lf 10134610055) (lf 1135014321366990912) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 846754799969337358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9371950412022486253726) (lf 3424565)) (node (node (lf 1677910035) (lf 7084387479601361141788) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860077) (lf 1441920) (lf 68723570860077) (lf 68723570860077)) (lf 139104127590573) (lf 3457383)) (node (node (lf 999903581552459918) (lf 16577151002) (lf 999903581552459918) (lf 999903581552459918)) (lf 1728707) (lf 1040503) (lf 954870333587488792)) (node (node (lf 103915728511141) (lf 846766893925957640) (lf 103915728511141) (lf 103915728511141)) (lf 16443416725) (lf 70926889590849) (lf 878304193461829676))) (node (node (node (lf 6346382602072256233604) (lf 1026943869671735392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2023609) (lf 9933160468) (lf 2023609) (lf 2023609)) (lf 13134604257418382426148) (lf 3473729)) (node (node (lf 12416393365) (lf 1144019866925006912) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021037) (lf 15838576710) (lf 139100906021037) (lf 139100906021037)) (lf 1144045712696983726) (lf 3506547)) (node (node (lf 88255274378863047984037892) (lf 573491) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1679555) (lf 17114833147) (lf 810733704162213916)) (node (node (lf 61027123585039) (lf 666609719254876172) (lf 61027123585039) (lf 61027123585039)) (lf 15101239449) (lf 3514795) (lf 1026916381881040942))))) (node (node (node (node (node (lf 286739) (lf 1135014320159031342) (lf 286739) (lf 286739)) (node (lf 131404458762415) (lf 90169349013516) (lf 131404458762415) (lf 131404458762415)) (lf 16711950489) (lf 3326217)) (node (node (lf 1171471) (lf 1117015865977405536) (lf 1171471) (lf 1171471)) (node (lf 1564823) (lf 846758098370002964) (lf 1564823) (lf 1564823)) (lf 16443547813) (lf 3260741)) (node (node (lf 50031738707987) (lf 1135030259722092640) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557073053) (lf 15972810832) (lf 106115557073053) (lf 106115557073053)) (lf 62129856946257) (lf 3424633)) (node (node (lf 8412526040113757855906) (lf 1466448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1794255) (lf 17114816731) (lf 878307490923020316))) (node (node (node (lf 1335443) (lf 1144021519816441908) (lf 1335443) (lf 1335443)) (node (lf 797232803100295312) (lf 846753700323491852) (lf 797232803100295312) (lf 797232803100295312)) (lf 8389402715) (lf 3408153)) (node (node (lf 11812348044) (lf 138551552344176) (lf 11812348044) (lf 11812348044)) (node (lf 12416622761) (lf 130852219371546) (lf 12416622761) (lf 12416622761)) (lf 16711983273) (lf 3260753)) (node (node (lf 4093878299) (lf 8590909448) (lf 4093878299) (lf 4093878299)) (node (lf 4228243487) (lf 90165322760228) (lf 4228243487) (lf 4228243487)) (lf 2056403) (lf 107213927612460)) (node (node (lf 1333096278779019272) (lf 12013142084) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 6375989319) (lf 139105000128700) (lf 1144021518205829148))) (node (node (node (lf 11074117765) (lf 954870336271843392) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 90169483231246) (lf 64324987297813) (lf 64324987297813)) (lf 53332690001951) (lf 3424553)) (node (node (lf 46732801155093) (lf 1008908580776837178) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486450842) (lf 122056797306916) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16846282987) (lf 3277151)) (node (node (lf 10551960982613777399830) (lf 12013699092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691421873) (lf 122052099571782) (lf 106115691421873) (lf 106115691421873)) (lf 16712114405) (lf 138551552508028)) (node (node (lf 1417261) (lf 10334978056) (lf 1417261) (lf 1417261)) (lf 5704933395) (lf 70927023841393) (lf 864783496760524840))) (node (node (node (lf 1188972292462395396) (lf 116557561593940) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 974905) (lf 693635711844433940) (lf 974905) (lf 974905)) (lf 8657838161) (lf 3473719)) (node (node (lf 10268893331) (lf 9371756731943835041836) (lf 10268893331) (lf 10268893331)) (node (lf 68723570810925) (lf 129754989428796) (lf 68723570810925) (lf 68723570810925)) (lf 9298226494919463764140) (lf 3244397)) (node (node (lf 319523) (lf 1441843) (lf 319523) (lf 319523)) (lf 11953940565910645915652) (lf 2023655) (lf 1116976279800709144)) (node (node (lf 130304007577741) (lf 122054381387784) (lf 130304007577741) (lf 130304007577741)) (lf 14967038103) (lf 70926621089857) (lf 1026915282369413164)))) (node (node (node (node (lf 1106053) (lf 954870335466537012) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 9395814412) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778331) (lf 3260685)) (node (node (lf 1216014783430647814) (lf 1144037463741677664) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9076653869361316282518) (lf 81369229738004) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 56631493189671) (lf 3211591)) (node (node (lf 10404369013426366930962) (lf 9372081019704308629600) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971885) (lf 130857722298476) (lf 139100905971885) (lf 139100905971885)) (lf 1007733) (lf 3187075)) (node (node (lf 8412526040113757855876) (lf 15838576691) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1925315) (lf 9372081034554964132026) (lf 1008892087766876188))) (node (node (node (lf 1089541) (lf 1008908580441292858) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 1062926485121695756) (lf 1466419) (lf 1466419)) (lf 6510256157) (lf 3522841)) (node (node (lf 82814444134824463330082835) (lf 1135043458626453624) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711688377) (lf 738675009874329626) (lf 16711688377) (lf 16711688377)) (lf 1925227) (lf 3408215)) (node (node (lf 4093878285) (lf 16577036300) (lf 4093878285) (lf 4093878285)) (node (lf 17114341567) (lf 122057602613318) (lf 17114341567) (lf 17114341567)) (lf 9224480056518695862450) (lf 105562781081664)) (node (node (lf 101716705222821) (lf 7986610246) (lf 101716705222821) (lf 101716705222821)) (lf 6375989263) (lf 2089087) (lf 963877533244899358))) (node (node (node (lf 1543577607) (lf 1026926277485690944) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 9530032142) (lf 103916265447589) (lf 103916265447589)) (lf 105785658228184424664121374) (lf 3195179)) (node (node (lf 117110136348821) (lf 1135030261064368224) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026797) (lf 12617908284) (lf 35738222026797) (lf 35738222026797)) (lf 62129722662957) (lf 3375461)) (node (node (lf 122606218076303) (lf 846758101792555028) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624304816) (lf 1071986461069115462) (lf 106115624304816) (lf 106115624304816)) (lf 16980549845) (lf 878287699444989976)) (node (node (lf 4094009357) (lf 557064) (lf 4094009357) (lf 4094009357)) (lf 8043744303020015894674) (lf 70927023808609) (lf 1026927928699289640))) (node (node (node (lf 1155085) (lf 1144030862913814612) (lf 1155085) (lf 1155085)) (node (lf 974887) (lf 103364025614356) (lf 974887) (lf 974887)) (lf 8634112179769926238370) (lf 3391803)) (node (node (lf 14429708439) (lf 1008908578629353530) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187765) (lf 655428) (lf 106115557187765) (lf 106115557187765)) (lf 62129856929839) (lf 3441009)) (node (node (lf 1351717) (lf 12617932860) (lf 1351717) (lf 1351717)) (lf 12027736550504384708614) (lf 1693419988264583224) (lf 711654512359882780)) (node (node (lf 846773498580074636) (lf 639588118269378572) (lf 846773498580074636) (lf 846773498580074636)) (lf 1843415) (lf 3162371) (lf 1116987274916986924)))) (node (node (node (node (lf 1597573) (lf 1026927929504596020) (lf 1597573) (lf 1597573)) (node (lf 106114751783081) (lf 130851279847436) (lf 106114751783081) (lf 106114751783081)) (lf 8255168603) (lf 3211535)) (node (node (lf 7600842263877932630150) (lf 1117018065000661092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639541) (lf 90170288537626) (lf 8120639541) (lf 8120639541)) (lf 16040911015) (lf 3162443)) (node (node (lf 8043618171440365453450) (lf 9372081032898448162936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697948) (lf 1062946280089419812) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 811059) (lf 3383707)) (node (node (lf 11745435815) (lf 15972810803) (lf 11745435815) (lf 11745435815)) (lf 8634058124478226382986) (lf 8658067565) (lf 1035913685531148316))) (node (node (node (lf 4630585349) (lf 107214866874426) (lf 4630585349) (lf 4630585349)) (node (lf 417811) (lf 76974404534284) (lf 417811) (lf 417811)) (lf 1567305452923551772) (lf 3293467)) (node (node (lf 10403111059) (lf 1144052856904466556) (lf 10403111059) (lf 10403111059)) (node (lf 4094124059) (lf 999883785980477466) (lf 4094124059) (lf 4094124059)) (lf 8255299691) (lf 3539287)) (node (node (lf 103914386137229) (lf 98415686582284) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 103362683502652) (lf 12819226783) (lf 12819226783)) (lf 8121131093) (lf 123154967126112)) (node (node (lf 3959808045) (lf 666610811518697480) (lf 3959808045) (lf 3959808045)) (lf 16040714383) (lf 140204578824383) (lf 107212987826206))) (node (node (node (lf 2617368583) (lf 1116998270033264704) (lf 2617368583) (lf 2617368583)) (node (lf 134702859460773) (lf 9530507278) (lf 134702859460773) (lf 134702859460773)) (lf 9371954918371161194702) (lf 3440943)) (node (node (lf 7822230218758660702340) (lf 6862945485923151052828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064504349) (lf 14899609694) (lf 33539064504349) (lf 33539064504349)) (lf 13429788193594314407980) (lf 3359079)) (node (node (lf 855771350710796430) (lf 10335182874) (lf 855771350710796430) (lf 855771350710796430)) (lf 565315) (lf 16443416757) (lf 878300893584719896)) (node (node (lf 59927477723173) (lf 15838576648) (lf 59927477723173) (lf 59927477723173)) (lf 7852433477) (lf 70927023611969) (lf 1134999474403246120))) (node (node (node (lf 1206988891270258692) (lf 117660831318102) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564857) (lf 122055723565076) (lf 1564857) (lf 1564857)) (lf 64328745918533) (lf 3350935)) (node (node (lf 31337759285257) (lf 9371954901322555981888) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399665309) (lf 1048644) (lf 103916399665309) (lf 103916399665309)) (lf 140203773452463) (lf 3391859)) (node (node (lf 55528894308389) (lf 1466436) (lf 55528894308389) (lf 55528894308389)) (lf 876611) (lf 2056315) (lf 878296495806578716)) (node (node (lf 4228243471) (lf 666609715228344332) (lf 4228243471) (lf 4228243471)) (lf 1761433) (lf 3318163) (lf 1144021519279570988)))) (node (node (node (node (lf 1597575) (lf 1116999922052169780) (lf 1597575) (lf 1597575)) (node (lf 97318390276241) (lf 738667309266403340) (lf 97318390276241) (lf 97318390276241)) (lf 14967070875) (lf 3391763)) (node (node (lf 9731948684) (lf 1144039662764933220) (lf 9731948684) (lf 9731948684)) (node (lf 3825541145) (lf 10335338522) (lf 3825541145) (lf 3825541145)) (lf 15504023721) (lf 3342667)) (node (node (lf 33537051025429) (lf 1466376) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592303) (lf 846766898489557028) (lf 4362592303) (lf 4362592303)) (lf 2007267) (lf 85771571781660)) (node (node (lf 22542605918217) (lf 1466496) (lf 22542605918217) (lf 22542605918217)) (lf 5436465223) (lf 139105067180221) (lf 1116999920441557020))) (node (node (node (lf 2483200005) (lf 1135014320964337722) (lf 2483200005) (lf 2483200005)) (node (lf 1466515) (lf 666610815545278478) (lf 1466515) (lf 1466515)) (lf 1826911) (lf 3227941)) (node (node (lf 46730922074131) (lf 837764098355052588) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001394393243) (lf 103365099356196) (lf 138001394393243) (lf 138001394393243)) (lf 16040960235) (lf 3277149)) (node (node (lf 846763051944411276) (lf 9530433550) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 70922862583869) (lf 1062952874743267388) (lf 70922862583869) (lf 70922862583869)) (lf 7852564565) (lf 13087408240)) (node (node (lf 1342104577880981538) (lf 78073915621384) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1513271053890756686) (lf 1148555360443547838) (lf 1144021518340046878))) (node (node (node (lf 11208351879) (lf 1144019867797536832) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 78070694838286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1843297) (lf 3473717)) (node (node (lf 2080579607) (lf 837755300114546716) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860061) (lf 12617023548) (lf 68723570860061) (lf 68723570860061)) (lf 1135037413930598604) (lf 3506535)) (node (node (lf 999903581552427150) (lf 84670986248218) (lf 999903581552427150) (lf 999903581552427150)) (lf 1859779) (lf 974951) (lf 1008913529116033048)) (node (node (lf 97318390243469) (lf 11812208648) (lf 97318390243469) (lf 97318390243469)) (lf 134154714497172) (lf 70926889525345) (lf 864785695783780396))) (node (node (node (lf 7526974222789667537028) (lf 1026943873429831776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564851) (lf 792723704303091732) (lf 1564851) (lf 1564851)) (lf 15906676963) (lf 3547567)) (node (node (lf 101165338640532) (lf 9298276011418640646208) (lf 101165338640532) (lf 101165338640532)) (node (lf 139100906021021) (lf 15972810822) (lf 139100906021021) (lf 139100906021021)) (lf 1076488969238724782) (lf 3309941)) (node (node (lf 88255274414894044026257412) (lf 1466438) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1794253) (lf 16980599019) (lf 878300893853155356)) (node (node (lf 11142328850567594819598) (lf 84671790792716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 2040021) (lf 3383707) (lf 95666840666158))))))
set_option maxRecDepth 524288 in
private def p20455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6411885390ed213dc19287968bff0cbc2be855b00da01a45e2834d027a169c15285310ade1c0c2ff86ad0dae1da43c483c30f191d66034806d02720c143b786d7901a2e9c3be465980d601a42f38b9a8a6b15f42b28b8d0b7e0c6c19a833b0672198432c85350eb2179c3b146598f8e179c3e8453581be0a8c29a854d0b46137436b85e7106a19643ff46d790521fe40db87de8a6b156c36b85e710521fe429a884e8daf156c41a87ff112214d611981910a6a1f0a330c7ab0bce1ed2192c55b032615bc38185ff0cc21ab436b8273092614541f1882d064a1eb2324c7170e0505860b086488cb306dc3f54649803219242ee85d910a5192645285e710b5055e0ab80f883df1bcc3244161803205840f787f30bb21faa0f7c32f00321de40f7865900d6086c1a8827904191de61978745003206dc41e474580da08ec2c482c882c300643a2801100420584180830701a200643bc87690f4217643cc47799042176440c476f8546156c11885390ed21de43c0876f03220c8c06f87c384e619842ff87030add1eee06887718f861dc43b4c0c30f39058600c874502c21f5c2ec87d08e8b1da42ec876282c3006419787451706058216dc0e101be1eb20b0c65903220b6c07080df0f76176443a81610f691d160358213041a09e41a546598ffe176440242db85422e742ad806d00d220f4119832304e619842ff86590e0604f416d88a510321e6429982d90186092a16dc2a10ab6176441085390add07be3a285d90e7904fe00c82db027e22243f1878f0afa2f2c18485a90b4e15445e081ee827f00642f285cf0fa222a400c813f11111eee07080df10f205843dd413f911a00642f282db00da01a401180110afa1fac1848b9d0b522f142d3813f106a13742a887990316224440c82d702ee287216dc01905b622345e5c84b0bce22025e4c67b0e0f1c24383488d977a006216dc01905b6222644488810bb62292444c5d90bca222241ec83d0bb220d216dc01905b60b2c182888d178f2edc40885e51031223600c87cb0bca1f4216dc1c705b617942ed85cf1119287603680691556049450e4bc5804200442be85a70a9e154406b488d872a0e0c45488a50b5215f4271854d0b4d1e3e44085cd11190b6e5ce882f0f9601b4034813d0f1e0b6c44085cd0bb222344448bb70afa2ec44084bc38bca173c45442638472098a5cec06d04762e725e0c2210e6d2efe32486f30e1507be0348023002207bc26e818a977b17945ddc5e910a52ee64088bb78542156c118853902e62ed62b7824902bb1cbc382415982b20a1c0ae4bb382562e8e09089fe8f3b01b40348ba28ecf01b403481390ece1e72292c5250b45058619d8160976315442d34ba58afa169a3b3c06d00d210bc4428405174a1d9a5d4c32f06a118a63848628973b0ca416048ad8aae0c142d3416180da01ac07781608e931acc36ec6f30db9189e31380f88deb17fc37a851a8c4f189c397c7130cb51bc62c485be8c8f17fc3308272894319ec22ac7090c8d0fde38b86d6841f03e41398b6f0c49055e31487090cf5039e37986f080332e7400c815700d601a404f87490ba6100c39b40a1861604f200ccb9d072a0e0c03580690e5e0cbc5d8801901421d0439b85750ae612942ef834b0e8a0c242be84e30b45006600c8bb10e5e2e74073815780d601a422a40e7865e0e541c9806b00d2009401180210aea15cc25084a507fe0fd423783cf07ee177c1a6809f01ce15941c9838b00da01ac5d4845902ae0a0c145852f0b6a083a1fbc06b00d2027c39b40e7844e0c243a2401997621cbc5ce832f0aca10241fb88850032177c2df857d115900661c9838b00da01ac01280230032004422c80e702ad2ec60358069013e2ec25d7c565067216fc2e0852904060a3a5d4c3390aca16fc2948ba88e5f2e745d7872f1763100c3a0472f8e5e17ac39b4baf80d601a404f4bad8afa168c0f285a69757215c2f58884975301b4035802100320ce42e0815d040603c41474ba780da01a45d2c0c51747298409289f0940304ac0908a008c5b128427f45fd8bfa18b222ac09f0e81058622a8160974308ec2b285890a5d2e7e11c825c973b01a40358b9b813e1cf2130c23904c12c5e2be85a2944b072c0e68a2494372c5c0e98a1a97331b5c38b8624972f05d40d24b958dae1c5c3214b938e2e1ab22d6c57d0b79066e0b5819a84b708e412d45a98b5a14742d44b918476160c163435384760b0218fc31f068a09cc5b78678869f0d4c13b834e971f23dc48485e71219244647c89110b96244a5c6c32f0b7d2e2e034804500fd1b9e03481eb0732011c04046858dce195e380868483ff07fc139865717131c2433240e983be0202073c0e901ce11641c9802c970f01ac04b4b858e1e19322fac0730c1a17d4342836497070a941a64b818c1e2dfe37586be96fb0d5c23d83648ca70d5c23d804306c917de2fb865296f7010c1ab836502fe2de634486418d9219025bbc41b0a5d2dd625f84e28c9f1c443274b73811e2d965b2864e8d5f0f8c28d86af16e31c4c37b468d8e1e1a325b7c7170cc12db602c808e96bf0cec2be8b5e96d70dcc0e04b698e1e18525b3c70f0c612d96388861696c71ba4364861096c3183431fc7010c7d0f0e1e183e296bf159422985be96bb0edc04d4b5b80f205025acc1b3035a0a3a5abc46b0925) (ReplayFast.packedGroup 6 0x2d241d68b468efb0e8c1d08b4c8ef300a41cb477581e6034a22dc5b908b51dc62c182c28edf0d7c297476d88c610e23b4c25101ad184e33b86128d771c4435d47678166107c0894763806201ca3adc5690aca11723acc03100cd1d46069830301ad18d6375863480eb2d8c03a474d847e08f401646e98d921ba426b474188ce2bda12ec03d04b91cf601080130732021238fc19316ad1c5636486e88de3159419a86f08b7f15942df42c180da08ec160461580ca185438786008d3f1a7c1bc46d786961a8a356c03d0d0701cc1dd866d8c2619dc35542c186660b0232ec0730c1a019c302c7010c09196e38886e48c4f0cbc1578350857708cc15d45fb8e2e1c522b8c419028a042a1f9c28706a10fae12580728717185c1a5c7110d050c9608582db96ce182212ec07106c6092e30986770d150836092807083071a443808618827f1c2432e40a38e2e19b2050c55b0ae10096051801900da01a410680a110a600941fd854f07fa0fac450876310ea0a8c2e880e1115215f42d382cb03060c4440c8539027202ec09f41838f320b6c2a7857d0b46169c2b283fd072a0e0c010801107b6189c068402580da01a40128139004a083400c80a30142214c05d886700da01a409e83250622101c40c88a10526150436b4025841a006405180a110a60e541c98383004a0084008879905b6034c06c840707e608e42a888a1079e174445485650afa169c2d1852f061e11fc27140a181421e641fc824b0b520aac1ca8383004200441a682db04fe03642a88182849702843cc802100220c1406c82da841b028c1fc820c83070aac0c1825d0302138a106c019041a0aac05080210022092c197834d06a20c1411180d905b61c7a0c1c54d055608e4182818304b9092e10680a301420d2c2e6840510de14dc3d2855b00da008400880d30eda17fc15180c5104a15bc11887050bf6196c12582cb05ae2e44420434b880a100c1a5420d8716028c00c820d0f562d7c42f85cd0d5908361c58019041a1ab62558856841b0e2c05180190b9a217c1fc857d0aca0e541c98383004a008442283ef10920f3c072820d087e192414b88090aa2169c2d18627861e138c11c849f88fe14ba106c4a3041905760ae86608717028c2f3840307f210141a5c86b064a1d9a106c57d0aca0e541c5834a827f189c33040a38032028c25586ac8147006405184a7041a228409f8750841b006405184a7027e1d443a6413f872a0e2c0358565065e16b424f8197042e0832051c019027e1cf403580690446028a09fc13f07060e5418484e300220c14011818d05ea0b2c3ac875b0e82207444a8179099e2b223a0c5e5105e204443e82330a721d023adc7ef0bca1f8a3acc4ab00311d3645885d3110914d611885390a691d060bc85358ab60a5c5da413f803204fc11c82a70aa209740c18181072a0e0c27185a8827f0064255813e869716fc32c833909fd04fe00c86ad05561d041a588850ba604fc458434b8e82006435682ab004600443a8874d065e0d2c10e818d0a691d0600c86ad0556008c00888a10ea20cbc1a5821d0a6a1d640c646ad8d5a22045dd88a08d5b2eac35685e5109514d60368b9100321d043ac874d110a174c29a88b08e9b00641ca838b0ea21ab42f285650afa1d34425475980320e541c58881114217a43a888530aca15f43a6c2ab065e16f41a58217093f127c27f47418e9a1d042f285e90eb2214c155834b065e1d423a0c383072a138c41c881d112a1fbc3a088a08eb31d3435685e5106a214c3f58217036e1ffa3a6c383072a138c4178811110221f43f1874182f20b542678b1c8d5b179c2f488808a6b22845d582ab027f0cbc1a582230e81006600c813f177a1d6209fc0190eb2173c2f2874d0a6a04fc15687d111520cbc1a682cb06120c145e387ea8c93156c29b83c30ade192435647598e9a14d409f80190f961d643c782ad065e0d341658309060a2ee43f14759803214d45e54755834a09cc5b786428ea7051c1398b890c711d465e1878e8e9b006429a888885b70b6c3ce4745866a1d1236bc2310ab601b4034856f0e0a17ec32d824b059604f2330c231049519662b2857d0b7514d6202813e85b701b40348bb282c3048454e413f8032058409f82db116a176445442db803204fc2e685c5114904fe0b08019027e1db42e68762827f00640b082db0142196409f85ff0a6a1da436b413f85b604fc010801101420fe406946598f4a17343cc45ff84720c14152855104bd14d61fc813e814301b403480a085b7058409f801905b60fe4192c06d00d2008400880d301ae0c4409e42db8e9a01a403681390ba217fc3d241618032058403680690cb20b6c3a887c7065e0c945e2834d027a0a943b843258ea20084008830b060a1eea16dc019027e058429a8453087e114432c82db0cc21d341928bc48e9b01b403481390f0a17fe5d9879c864b01b4034832510120c4417c830f04aa1e1441487df020627fc0e58a96864b0b2c010801104822edc06883130fbd0b6e2be802100221d3416d8759064a153c45685a70f520b2c185830901a217fa3a6c57d065e01b40348753178a0d3409e85a7054a1d342a787550f3a03243ad475385960c141848755176e1d4a3acc0df07f20c922ffc769176e1dd2192c57d0aca0cbc2de84eb0e8a0a8401080110bfe0c2c18280d30dae)) (q (ReplayFast.packedGroup 6 0x18141b5836d031e0ae40324be58ac612b2260c4e909c615fc26042b981c2064c14f80f90c4a18ac1fb864703de0ae40d281cb02ca06fc0e184f30976124a5f1c1b103c208b242bc1cb02ca215a5f0c5f30c192f7e095807096db0ed45b64bdd83e60262408c8110d411aae30d86aa97b7181c35545f18be218725ecc6910d492f5e336807297ab10543344bd3873e2b82326c0430c9a2df25e8c4bf0a012f3e3408774979b186c34f438b87160d923b3c14f0ecd2f2e04e881c96f3160c162417d96f205f25e3c32303fd2f160ce8226978711c45ba48a1875222825e0c201177b054c04a4bbb808611ec1b34bb980b20eac0464775806e0d8c3ba8064976b104c208803706d601940708bb48eeb0f443ba4bb586c60d941b5836d07ae11ac3574bb38966070259bc117166e044a5d5c2970ad92e9e0fc87f89737162419a85bc972b07cc19e822a90b7010442d4b8d83ce02025b6c14f083e025404c8397003608145b68118890302742404b898566045a5b8c3ad0cc9080604a8201170d0cc619882c296df026c19bc15302aa0a3a100c33704012db62c582c296d7180c3d0871696c709dc0ad476981fa1da21b7c36d06de0e9c1f14b5d897207025abc05d00be0a3a3d6c14d0f592d4e0c987c78f8e16ca5a6c54b0aea2e7a5a4c6ff08b90f961f283ce968f12c427984d4966f0ccc3664a1d809a0192456c8ad00e122d61cc81eb008e0212458c24b0ee121ae1ab886a915b092c1b244c1898214ba454c36d03e6122c27f4781897205943c048a588e20d92450c4b90cd1060e013818881b70db40c187f881ab036c00980d4911b071c0394889884214ba442c46b0326124c29f86d90d3a11f2440c1b1044d21f60f081b110f301240c4802701a521d619886cc90df12e4332486b82560f6412e486786961814416c82d0ec5217e0e587630c122da438446fb8c2218242fb8b690df5216e1ec836290af17bc429c60900ed212e19a85890b85127e241849e8da311f4368869690932dac380470987621c22422c37b0712138a420c47109c520f61ab80530bf21a2c1b14839882a043a41ac61300e120be1b583630d1a1a02416c03d031e20a60ba8364904b121427148218a9e169a406c80d1031207602381df00f920660558121021520465b4808c901b18c43b8480982ca0702402c681082a19923ffc5f90d3d1fbe25986688fa31fbc1b247cb8cca1b8a3dac1c10caa1a7a237c16d08dd1e2636486d88f0307e40e0477d825600e403b477187b20d9a38fcb67082a043c00486648e3302cc0894717806201c2389cb5904551c462598664864b1064192470f809a0232240c209013111be240849508dd1c2602681f9011d1c06026808e8dff162419a82c28ae305142b8800301191bf6026860916d2023a37dc08f000a070237cc0310f9517d601e85f4864b00e419246f7873e1ed2379c39f07791b4e1ab87d088b70ecc22d45b38abe1c7a074c06901d115862af8b568927157c249436386ae0d8a1b3c35706cd0d861ab836086cb0d5c1b243e38ac20f8a1e1c561078515b62ad856c8adf156c2b7455d8aba16ca1b4c35906d10dbe1ac836e86db0d641b6424984620922126c23104990dae1ac836a8d9b08ec3b8467f8cfe1e0234cc3b50f1119fe1cf877c8c5f19fc31746778e121a62310c7090c4117e633b85f88cab19dc32a461b8cee186a334c7110cd10036388800c8c7b1c4431e46b58d9a1ad2368c6f30da51b2638986f68be31c4c2f8469d8e261b42337c7130cdd02be38b80ae8a871b242a1469b8d921c6233ac6c90ce917ce38085f28d231c0434846658e1e19922f7c70f0bdd150e37f85428a371bf428d46998df2146a34bc6fb0a350de634d83788cd31a641bc46678d3a0de2332c69706f109ce33482728cc7199c13946218cca09ca30ec66304e502be30e80ae8c3f188405745f18c3e02ba006c5f1001917e62fc800c8be717cc00645ef8bde00323fcc3ab16d916b62b285ac8fe715945c6411580da045208bc06d022d04660368118812701ac04946eb80d62d7204dc06b013516ee2b285ba859308ec16442c784760b1a2e1c5650b8516f62b285bc822701b408943cf86ba0f3a041c06901050216034808480fb01a403e45c18aca170212fc23904bd12662b3849888df0d7c237409980d6026204ac06b01290206034808080ff01a403f43e98ad20fa204bc3b7012d1b1e37586c6864b0474055832500ed1fbe1a586028fd706c40c447e38c16185a100c201051d1f7e1db87d7841213fa305c7110c151f4601e81d908f617d2305c60b03a601ca3e5c75900ca1d5614f87548f8f2e540d247c386ca1eee34284d4841700f410547b58062082a303c6770c0d082e1de86a30f4201c20c7c0530eb1061e139851b16e2198a00ac18f002a061a04bc06b00be082c04b47ad82920a3a3c0c781074e0ea45a9466b84e619fc33547ab8a8a16923c4c06b083e053c3c447a99416049454d47a58c061e86388860a8f3b165c59b476780da1d9a35fc6bf0dd61a1a3c4c113003602522c3c5870b7d19363c4864c8f3304bc09389fe858b08ec16247978b3a135a36dc7090db51bde37b851a8f1f00740c4463b8d9a18ea3c6c6bb0d451b9637287110d45188e38086228c6318c43c4c70f0d011ac638486b0858708ec1614785898e131429747818efa) (q (ReplayFast.packedGroup 6 0x42e05680df021530360278c0c984b04c45c54bf9875e2fe2611c0471845043620a82b7021e001c0864c2383d202121bac05306ea1bca38fc2b709721c7a3c6c78d087130862f98651038513a610484e8966b28bc0e78b348f1f003c3c74637875230621bbc3a5009a0ef41bacbdb00cd00261ba800906ee043c15b86370bee070a087c2b7024e043a60fc25503092fae0998766877f11841d083be97bb0dfc5f548a98746216c36b826c8ef30c242d442bf80da108c15f87788da30eac4fa44b7896212dc3684667890a0e640f58b748c6b01645b4868d1152023a1bcc4b303a20adc1bc86670c6a17dc08780070f8d2df60218b7d0d1217dc38a847b02ca07342598b7b0f8e136412082b30b220c620dfc39903da020a086cb67170a04340df814317b9307637284d4983700dc1b14b3b807a0d8a4fac68d16d201644fa808d07c22cea3acc04d126605d43ac494d929a158260cc05306d9305e1b186bf086920d624284e08d8710e441a86c2982b2d6414783490449304e07283c29823053c08c4c0f809a0e94304860d16d21814047808d00ce2fbc06f832703220a7c107463b8c760192606c0510c8d302e0d88014981306945dfcbbf0add301e111834e980b0ab41a64c0382ea05dc17647798ef2045a600c221069d2ffe02480d7004e062a5fec3ab13e92fee1d283ba97f305143874bf783aa01da5fac54f0b452fce229833b0b812fc601b87d117df00dc0324bed807a01ca5efc3a5011d18561d2804d0c2a023a2b8cb6716d20ebc2b848ad807a22b25e9c3a507792f2626688da976b14e45d543eb807a0fac1b14b8187220e1c5b6c5670aca13ea3a6c04d00cd0e4e1c6839305060186030874c96a718240394b3d89620e8c3324b3b8286116259cc12b00722e0421b4b2d881e0e843344b1b80b20db2544c14f16da007c04a4a5d8b62113a4fac05906d5206620a8818929f1afc21d493380620134380808d0eb2019419380df03221be23e3c4b3038500e601c8bde8f87014c1b5476d8dae0d8a381c1250ddf00f403844e9876e2e1a270c4e1070213a2228c57d08a21fca0ccc02d0e9a066414745818afe16041cb46db881e199a2fac3570be91ace29c856e858b0ca4162456d86060d321a1c0df018e03e214ec5dd053a15b45e483428d2f0e941de86ab011d19de25f84e48b8715f42df4543881e1db228dc14508322f3404644c18c1a1e8432b8b7d0f8e0d9225ec1d900e512ee1dd819f01c212ea213cbd90de502be5718adf015e27321cec1df010909ce19d85c284db119c28483b8817b0f3c26040af86ae00dc05780bd06e60e741cf83a3074a2cb459d8a5d041202745c380e9001e2c6c04081c703ce2ce459e847b0a161f0a05ec0bd15c106ee2c884e481ef0ee421384d2817b03dc029803706ae09b434486810d16195c1a585f70d1a181c352836d06d6019403383bb0de6157c070829f0326118423381bb0a2a0f6425c848d09e6199420983c9084e0f8c3598b930d6a07bc38181a50142059441e81c1046e02f40ba85430a3509b6029803706ae0d941b1853f10b60f4c0dd82730c02181434686a506da0dac1dd86f30abe11ac2308467084a199445084bd0a1a1bbc358867704da0f0a139c53f00a60194033829f0d2e1a341394697853e0db41b580e101f218941fb8b930b660f0c20788a089771184233851484e71a841dd86f308ce109433488a1097612f428686ef01ce18a407c827104da1a5a07bcacf00a600dc1ab894f013a12cc4b6897114961b6c340868b06962da434686650c0e06ec3fc808d06da103c03280f701ea07d40fc82728db700dc36d893310b6011c0ef841514de02140988a9a929f00dc07486db0cae1a945f386f284e707dc13946db96fa2afa074c04701d1145628686ef0db61ac4249851507c525360b38195038124ce01b836506ae12cc5be86690f8e1a8c28386f2926305940b4c16902ce14623e3c0530c061a3c032806706da0a7c5a947898c0a1dd2367c7890b651a76029840f1769197e0f7865e8a3306941e5c69d08f902be5e980af15c10ae62128362815f014c01b8357129a02ec0578931126606ec1a5836506c614fc1e9894f0d421a94346860506da0dac032806708d6038414f80f90c4a0fdc37a85b3082622820ddc053006e180c34786a300ca019c1b6836b0776038414f80f903261184312862b172607bc1e183e3034a0f2c0b2883c815f02ec029803706ae1f1c15c87a1069601c4039836506c6072c29f8125085e0f4c21583bb0cd21a8425d81bb0d1a11f4006836b0d9e08dc07180ae8573014c01b83570c061a3c351806500ce0db41b583bb01c20a7c07c855f08c2189415c8b930a320f8a4a6c94d13ea216c32b86a5129f0eec2338a28929b00dc1ab87c710d6253c4a68a8905721e841a5807100e60d941b181c708e210ac27184af0cd11f1e029803703a601cc304860d0f421a3430286a306da019403386f3053e141c3e34beb8722138a15cc0530c061a3c351806500ce0db41b586f301c20a7c07c81930c4a18ac0f781a5039605940398609057217bc1e580ae8d3b1a7432247c783260d5c0e986d30f8e17d25f4c4cf06c91b7620f866382621c6231dcbdb077509ce13986630c761b740a38493082a12ec3324be78a162baa43ec48510f90ae601880530c22182430685f70d1a) (ReplayFast.packedGroup 6 0x306c21683bb06e60e0a135c05503ca259a134c01b01290996097896c8373108c444405592ce01540dc424f80de027a10cc017005606120e2c24f002903be059811881db15a4077828e8127159c5f2405580aa0714132826b0a22145c11984c904d205bc24281b109c2089c10286cd117e22f446483cb172d01560e28219045e03b416d81c5045e01541138229012606b41a3805d1232305202ac1c5043208bc076805485b708bc02a822704520d1c48c8b5905b605244ab405583e6015210cc48517c606c42708305002903b610483b7097e2db42748501044e0264076833b16b1071611b8235007a0d5c0e2896d123a073c10c4341854a0d120e2c1c504d212140d884e1002a0c141124269846e08d401e8357123a25840e5821980e618242f7805312f9071616581f3040a0824048821b043201540b7848517ba138400a85ad06220be408a81c5024a255a0e2c26504d609a411988df11c2235c46e81a50baa12841a04055846608d401e8961132e12e40e58055038917ee1a4822c837306e449d45f984aa0052056c043015915c6093871e8adb00ec42b451b875e146a2aec03710791476020880c86870a541a1426d87421b6a087c3a304d9002e20a810e8013002c004439385020e4a287c2a50ad9140e0f0882489fb08dc30f44f980821dc215dc399057513d61d58b1a898b0a5c35943e588360f92240c3b7090112f63dd836486730ed40aa8339013511be1828c2e88ab13142374389871213921f6c4b903850e561de86d706c90e0e1198235039e070a190c5f70f8d0bde277808e837300f41ab8237046a25f402c83ab0bde17cc17b86090c3201cc3fc823506ae08dc2f786810bf20d8c21581b90d3d0c6e3008bce85b7049438182db046e08cc41c42f7846e08d401e8be10ddd0b960248c1e85a300f4458803884bb0d5c12e40558bee0152163c05317dd0b061cf8c18857707b4040424b84961df214ec4cb0cc905f61d0817c85372f2446c429386ba1dba12fc09d09d1091e1b883ba83e304c43b341bd983a1bca0d3c3a30a0e0ef20bec4610775055e0f98bc4827f0d6420783a70cc903361d986d0818316042d340ad82fa0d92051c6250143216c07c408b808a0212044c2fd10e901d6281838909f900961cc8084804713d427c839680431e643d44019888e304a008c011004a226400c802111390066008801900460aac19783510022006401182230e75008e00880251132213c2f088908043171c448401195ba0bdc3f3801103ba2bac17b87e700220774036802303021f340108833053a1cdc1a982c7058222644278277063614743d982e50532097c3c980bb019a1d8406f815680430bdc3f3801103c201b403482b7140a2aec259873b0442213c16982d100ea1362008c2f70fce01a400882cb03e200844278c2d102a2d3444a80890ffa085439d408985960bdc3f38b9d0f9a0a842648395070601b4035889109be0a7405088330e160adc0738c291489008617b80210fcd004617b87e70022213c010c2210e750046008831d064230c2008c2f70fce01a4008881500421e4c1868a29163e00ec0b281bc80ab184403940218042004440a82f70fce01a402a867b0c5202240928a2881130c3c44c843310ca155c0458895055210041f682610ec221cc05d829b01590156619873a8043004417b87e700da01a45598aaf140a079401d8165157605fc32086110979004619e82f70fce1c6c036806900d608c414983410cf619e409f80a30022257c5598aaf140a29140f2803b02ca015455d84b300421e4c044889909b20a7437188330bde0aec060850f0cc1022612085910a7a0c5c33082b301823082010c2fb062620cc5c8889880230a4c1a0867b0e0e04fc17b87e700da01a40448a29144600443c98313113214f433080bb0271004608d80110cc22eac06480c3112a21942008760802309040348011004214e42a08247112a21944fe81a388020342044c293068219ec314813f0112047433085390a822254432840107da1d8443980ad81c203e2044c293068219f407386790bf6028c33d8455027e08c417b87e70e3601ac39d821f042a1f343fe88910322068c0448a5b128618840568857181a069a0d1c0310076068a044c1f90e3601dc30485710aba22743a2883301121432011c023002220540c58c2d043a213a17bc1c7072a0e0c27181c700da01a4011801118722cac0c68189187628e455d81cf15ba2cfc12a8a95023a1cec3c9821905ee1ff40db88329877008c00881c7031a01b403481d303a228a4502825513fa30ec44c831102421e4a61dc4d1112130e60e581cd14712cae0348b2b03a6288a616c2cd185930de0c881a4986b14f43304c33843e0d0414c87cc986320cc3a2889c985f0a945cfc551173d30b61718833053a22625d6c1cd14292e462bd82ba96c30c3c2d445338a8a2eb2044c4b303a601cc30886090e2a2d9c26c857b0a7a0aec3308415103202ac044429d80da0bf45c841bd80e62d840bf408b8a660a72044c089011617bc0de866496d700c40268b6b00cd015e23888ac80ab015402b8620868b0cb41a6415782ae0d12424c60916d218442fb884898570aa412f4c2983f2143231ac3ab0c692e761ca838300d20a9c0c081f1173e15542a884de8e6f0bbc5ce46cb8e721cdc016461b8c361b2a613c307069d)))) (q (q (ReplayFast.packedGroup 6 0x8244c1897f130225f430686570c122d9c30886750bee0fac2fa808702860714570812902462a7c0a787ad15f60a44493850b099a013c12180f5018e01443b8831f05d90716539898312fe11c40ee81c5002a08943d683030bfe2a7c08e829a82130edc104898312fe2d9c02481fb15c2042404d801b003a017420b818b051e09640e1817d15f5070e2dc80b50ef904264c1897f0286048c0848a9e80bf017c39b41238246001a084c7ad0166105a003c2b70f8e001c084405b80b6274c02d8a5103a61d8c369803d130a262457c81c30bf10a7619782af0699016e1c5806f013e0a7436986fd074a074c356845f139206c411381dd00b51bf64dc829d807a0d5c37e83a503a617d43b183eb03b60a7435646fd807a22f21c5c03d03e60e2c37e89bd13c20eac02c87e3011d1bf60f98a5103a61d8c3048b690ff22be21c5c1f3007a0e2c37e89bb11ae142c4df438b83e600f41c588bd83a61dbc0398899149d1bf60e988bc871700f41d2838b0dfa01ca429c383025e214a4f1c1dd0389277e1508c08929b10ac1b144db8a16136a4a1c47b10e9249e1d08628924b0ebc33248df8b2e2032293c5270b452016402885a8eb3119c44844d38962141426946df8aca01d235ac2f9022d112e1a586a10d4a0d945b486050eb10f06301861712650cfe28583c0819b04a407a80c709960bb40b3833f0df1016e01e80730f421a8c30485f507d60d5c22589e5124e24941d281db0ede237c4f4840d13c6016c06689e6889701cc304868d16d218442fb871512862b8c259859909ae14144f083ab177213d45fe8665129a039422586b50dbd257e12589c28bf300f42fc49438a16076a26dc47b09b6194a48ec24b147d090e01e812900ee183432b83630c0a184433a860906ae090c027480d8a0a20322fcc3ab09810c763b187a51439090e26580f5018e0bac0b382ed063a1be20e1c1c30ec507ee0ee85f883b70e9430f41c387620134304860d16d21814046808f03f60192027c129007a076c039860d0c46181430885f7096601940028003009e01443b881c301960c8c12181fe923312c428384d691c312c428384d48df70ec40fc86fb00e506e60dc8118917b0e9403986110c1217dc5b488bc8edb1db41de48bd917a023a14ec609084a0a7246fc3a5053a2f4a46ec4870aa200521c5c04d007a0e9434b8701099e0e2a0fdc0df064e07ec37c4899807a23822acc47b09b10f762b9825907ba15623b0c5070ec1206601e8365167611c440c476f8a0e0e8c30f4769960a11ec562467d883e19f2232c46515a91b3619482f50d991b661f0840a89971dbc032441780921da21b5c35f02da00b21b4c54d0911016e283803d06ae17d403983eb0d5a11dc23984cb0c12199434683c5082e1104364836b06d21b6402d849290cf2f5c37948338d461a94433883288cb119446f8ad91132237423248df91ba2b640e9850b11bd23861cf84c091bf2cc401e807309d60e7c26089de91bb2b640e9803d00e61e8435186f315a52366152828e91af00f4305c6f30c161a8a45fc4710be9147620a851c917b00145d948b190b60e0c34044f789ee12b23ddc5070f7522763f386809133142c2838b329123216c35f8890912b1a9407b4891882a0f64090843691131a8c0be486f90de1a021e0c467078122162d986b79732028225bc6b70c5e02821e1c053006e019c3e1836d058e03841e144b5896a12da1bcc41506f111962328ad490eb0d94342c68509b121ce1ab868d0d3a1992432c4b10752199241ec4b1075219a2357c3d707a61aba3d4c32f0b810f6e032806701e606745ff40b587b602d2232c46514111cee28384b108f6073425e471b88c21c6c1dc446595b220f43d48ad70e760eec2328adc90af07cc03a410d824e043241ecad915a60e7c41e86a3109e20e41dc484f88ce2b7241ec35706961fbc42d841514da07c454c48398a162b72419c053073e00dc35186a10d4a0d2c346860518360d9460c888500cd0f962338b10816b02d41f243c387861d242d948258236035240cc3d117fd20560f889c68f27011c3c9480d8962135a3fec0d9004e06323b7c0bf0bdd1936326876e8fcf105459e44db8d121c5426d47cd882a1ed23ddc47b0ec11ece0b18bb28f530e7c1d08b2e8f2707a403e457987460e7c5a7407d826e01f20c3c579030d1df63c285008ee300140008be903811ad635a83c28edf12cc0e688088ec312c425e4745882a049c1bc436187a20d82134c3b5029e09a408c419b8f5a125c3d68091033502de05b81188e771a8c1ab84b316591cde24b819a8e3f04dc06c40ef883e03ba38dcb2d0d4508a61028099065a08a2385c12b024a2982383c0150bfe08b20c1c01303051b6e0d7825100291b5e0a080ef02791ace02e8bbc8cfb053c375801b023119ee02f82008cf3081404c4661825e04ac537463190b618c440c424b8496216a314c03d0c3f2f5c1de456988ce276a1f3c9d90a12276a0a9c85b14e503ee1d1839f15fd02c602e815307ce02c407d80f08a2f11842338b0c8a2305945ae438986f60e22250c3a90f850f2e0e58a808707103c25c8b70838b06bc0e24373882a103c55b4319848e10e216dc23904760c62135c23f0476045a132c125152d08c61358055038e00f4039861104ca1e84351860d0cae19d42fb8233046225b41758985123a) (ReplayFast.packedGroup 6 0x32e17981188153073c239407183c2099a031c39f07750156038805500c6257c065803d00e201cc306865706ca0fac138804f06ae01bc054809f041d032e031807100aa2472031c07104e208c402a804f00c6092c01e80730f421a8c0738bfa80c701c4138823100aa013c094400382f6000c03180ca815314fc039860d0c0a02a430440e781ce09ba094c1290496290449c8467084a28f21e5c1cf083101c6435807084cf06c42428707106901c622d827100aa01bc04f826713860c741e5807084cf27040e383a50462013c01e83d506ca0d8c29f826717f6112e2338a7c87970eac547407192a6071c11880710236049453383cb036212d2038c03d00e109be23389c484cf00f4352844b0c0a144c133826f039614643a644b5890a20d400a818317ba1ad2225c03d08961a8a22dc055147510961cf83bb073e00f435186a10d4a1e841a58605105a20cc1b2836310e614fc1e984b4863b073c571427180aa21ac0278a7881530c74026874d053e24c42654055815213f402a80bb00de027c21289d3041f1094118803d063a1d8c304860d16d21a3430286570e9a0d9422d81e103ca2b8c097827109de166c1078b4a89df1d8c3048b6909de083e1d5820e89df06743088675164e05c46018b951091116e01e87630c1a18143048b6908b60eac57c44258462013c1d380e713a1083e14f804d0e0202340c8820e84e3157c27a89ae83b715142d340e787d600f4039860d0c0a18245b483a50d5a076c1ab831d0e9a1bf4380829f04e203e431580e708ce109428684ef0cc913f602a8a51007a01cc3d086a302fa00f4039860d0cae0d943d086a30c0a182434684fd07d518be233859b0631158631780f889fb29444dc8a4f14ae0e7c08783c2874f00f4039860d0cae0d943d086a30c121a345b483eb03b615845fd425196d21a342b0410189720942054c6f900aa0e9c37d81b1009e00f418e876301e6183432b881904aa012401e831d01e60fac1e883570ec61824026816f0c1a18143a6865706ca0a7c29f81690bde02a406980dd078e02ec037870309fa040409e4703807a1d8c30686050e9a195c1b2831d053e0fac29f816903de06940c888488dfb1d8c01e8c0e8df7013c4eb420f81be0c9c10746f9874e015402789d70176013c01e87630c1a195c1b2898f0ed2264c60745f981ba17c202ac1cf00a917d646e85a6856b2db415a459583962722132c1cb04c9164e0928aa4817b2f7405e456182ce0062260c46703962b321e0c1cb1591093e24281fa80e322b40388b6b0f4205d41e04055849e2b8c0e3804f007a01bc02a816f0362292c04f8ae7139a25b44b883a50782089c1ea87a103e60d8c038861507a2046c079887c88e7072c55f43d58d021a2c5b4860708b501561278ae307aa11cc02a84198396277202ac1c700aa0e9405d803d009a10641b28bf10d021a2c5b486070e0202343a68191064e037c14f80f90c4a191c0e589a28833071c02a83a5007a106408d807116d61e840ba89a3078110660e3847117ba01540e5804d074a00f44d183c10f420d2c038870306c62aac21784190e3111ce02781cb16390f560e58a58849f093c12a816f038e013c01e81b1002a11c424283650d021a2c5b48607074e264c4eb8b05131e0e9449943a7809e294a127c3a7049e0f5401e83650cae1a9434586070d022da40e384730923072c5624473807a0e945fd856908b71d340ab8700882f01343a683a502ae023a1d3c3d5082e116c0ba8b6b007a01c43d086a313b60e9c4e9445b807a01c43d086a3158a0e9c566441787aa11c40e3841717ba072c08d8ac5159a09944e483a508ce1c64026841997f6050c40844178396013c56443d58396291a1d3c46717f50e2e1d88419028a29720a8c15108b50c962458856803313d45fe8bb90ff206542b0874900310c7e1978500856b0a3c0e18501045616e42db87f28387080c0e1429b82661c62128c03d0df5090e2858a56847b08e411e8184838b0ed40a780948387081c147419b90d62a02049c05d065a024a0b3c7f909e613d2094c24b136d048e5ac8226819b2b8409f8ae48127024c0664109869208aa066c18b00b708e446c404f80b6013c4e9405b809e016c0d8812880b7013c4c4898500b600f41ab8af900a6074c0b3816f038a13ac10483b700be17d423881090dd6003c00e805d0f1e062c0ee83eb00e62b8c30886090c1a130433a8605074e0194581812314ea2c242cc80cc8247261c4c5825104b2070c147410989d6074c0848a750246050c104805f130e262c0ee89e3044e1e3c0cd833715420c94581410989d6074c084812395c6050c01e80730c22182426085f716ce0e9c0918b03029e2a820e2c16702de013c57c81d3160e014c4c48985007a0d5c2fa83eb00e611dc23986110c12183438a868d10ca181431b83c5031e0194248829f034a2c24321880d0b261bd20b3c04f02531b4c562404f809e074c4e8803d10ce142c4ed4109917e07ea028c1d30edd013e01e81d300e61e84351860d0c0a184433a85f70ede226430483eb07a217d4239847708e21b4c02d835715862bfc4be8981036208241db805f021229cc1ea804f0136003c00e804b0f1e062c0338bef09960774120829f01ea03140b38ae1034a1be432182b50dea1654175404f807a1dbc039889914e61b4c5618aff0966)) (q (ReplayFast.packedGroup 6 0x4bc024848503c206c40c48163039e0f5403b424f88e20d82066c0b1019906f62588507037907760e48808804f01240ee81b104aa036401382e4840b011403e41c58362093a0ccc255006e0d941b180e708e20f4408d83db0f4a1bba0abc1c909721232066c3b500921b6c0c4878f030605ac0cc8b6e80730ea41ac8039013a09bc289844b019a275c4e084b90732079c04189cf02ae04d440289c682af27244e084eb139a09140e4825b07ce2392066c44b04de00e404e8359019a252c53c89470732079c25c80810106003c1028a77165a1a8c32a40cd807209bc289844b0c2200d4029809d07520d641dc80cd15e60e6425c81650102020c0078157026a2a7405584150ffd055e04e84b915be09140e48637038a2bc40ab826c819b09bc01c8513089618441dc809d07520d6425c80cd092209cc15d81bf001e216c402868112b225741c182051545124609a81bf0d3222c45854273900a2a92066c4b904de00e422585130c220ee404e83a906b209cc0e48ae70732216c40280810d02033454d4273807209bc22585130c220ee401a8053013a0d64139813b01060e645738491154909ce25c826f0072112c289861107720274139824515ce0e6442d80810d02033600781c5019909ce13780390a26112c308816516f611c41dc8035013a13ac0358631073221140408a8904b6055c47284e109c6003c349857f012a0b0413984f111cd1abe34088a4877300d402983a906b2071c0f381e315ce12e40b28491154a1abc5858461081e2cb43da868f0d460b0427983b88d5f078c04e806b076a1a6403d8a888d3f14245884611813a0ea41ac8a6b159212e41cc81e70102003c5608611100a2a5a308c1c511622b1a225c51304de112c4e481cd096a273a225c26f0a2600e42258473039a184231bcadf09222a72225ca6b158202741ac885b0d121a0438a868d167a1f9c1c184a1081a2a5c56383e1076a112c34c4205876a13bc0e2805104522d64102813a8a2700e404e86e704de0d642898a790c6e29843f386a10cab043c53e4637813a1b9c53c8bcb026a29bc0e884fd14f9144e1378513139e22a44ed451380720274373826f0a262bcc318c8a91621144e137803917960d64289863115be04d454e8af70fce1a84087463183a2184627e8af68a27141c04e80e906fe0dec5e5835910b622a434486810cae1c5434687e70d4a12841df83e11552112e09a844b15ca134e2ce81d1123109be1378125824a2b12248c165092109be01c809d0dce09bc238851315de2c1442d86890e2a134c584451384de11c401c809d0dce2a2c4e18a91006e0d94344871509a62a4a225c135029e2d24134426f94ea00e404e80e906f606c40ef878f012a050c1ac84eb15de216c31886811542053c13741af8bfe089201cc0391422112c01c81ae889700e4577409183a2282a028c3b5178100e602889f10c2200e2028c03900a221ac4e04051809e21ac4a289490896109201cca0d139e00e4018809100a229e2048c12b0dee141c5794039807207840d88071090a20d400a818317ba17fc112809114e22bdc28486f7023604740898a9c807300e42898a0710d629aa289c513024918a635283ba8adb014c35186a10d4a0d2c346860506ca0b0403384710916067425645138a2615b401c4611915228622b6c165136a014c4f8804306b2286408786a30d421a941a586050996306a289c0390a26165402183a90a3f13ac1f3861e8a27072c029804307520d641f5862900e6197428486090c1a181432b836502e2132c53e44fd821e1b9446f4263834e1a8c32d88df1431096e1318555169a098c12d82a7095a147c13c849880732b044e78125141a0ea41ac8a71025600e437b86090f421a343518c1909420eec0be84ed07c2117c5788665076a103420a86b508b1049631b8aef024a027427e804500fa2b8c289855d87322e32289c3a906b212e40e48513091a2ae2289c4b907520d640f880b302622d445c5840f06fe1a7c08b86550a2513f64e9809d06b213ac5828a750732079c1ec885b02ca02042ae8681001e02ac308826e892302ac15b85f30ca213f2125c1c90df5049657786370496274c0928a10891b105415b869f0caa13f2159c2b3029e1b5c3b343d58972014c1d483590c12183434683830cca17bc32b8c190942104c1b1848d01c61aba092cb05131208c4021835909d612441ea811b024a2a843b3826f16a50f561d484b907aa1a3c60c848d0942014c021835900ee15b4304860d01c60e0c332865708261abc1b1464184622b8c1d4812f0d6618243468c190abe183432b8605097221ca125caef14ea2844248824a82f7107c0a7811282af059432085f702f6055c28840ef829e03ba37dc2b709f918de31b8aee89a7165c26946f98542069231bc4c913a62b143b486530d121a0432681cd0e2a1a345a386368d6b053c54e46b380762fda308c1c5154117ee0e681d3143d14663ed81770fd1144e15984fd82ca0fb2102c1e50bf501f60f1807c833301ac1028198800f074400344ef876a1aca25ac0430f7511ce021873a88b7103c509441988c2284a1eac03d06ae1e841a58669129a01da138cb8907d909be5818383160d099e0e789cc841f073c4b940e784aa039a0d7c86b14e9039e02480e6835306bc0d4828e8253073c57340e786ca0d8c23883d10ff9) (q (ReplayFast.packedGroup 6 0x944304403f873207b4045400b807e002a1b5c191172d0a9e1538b9e86c30adc55443238baa243a0aec53902ba2ed2126ca25143508f60d58911047a23f20d5c5af0499017e0d5805e85b7121c1ee42d186b222820f8c54103e10aee0f08834856701844c342838b0a0e5a139cb690d1a006206dc50109f607cc24580da81eb0c9c14f819101ea1d4a138c09d08c909be1de8bdb1439048e274805d041208a4091426d806e181432b88290e9909a6233850c84cf0e7c31d42638a9a1494244425b847a244412cc23d04b1093612d8911047a093212dc5cd0baa171c47f42598bc2245a11ec5e70ba208f2126c5cd0b8a23ea11ec5dd122908c61f4840a845f00cc265420f826a1a62100c137171507fe01b836483e30a54063824c8333157c23586ce82db05b40cc88f30baa24320ccc5d30bd624020b6c5e70bca173447b416b808e0e720abc061134d04a621382c081570cbc194858e801702ac0b285f30c66002a076c1e10362121400a40e3918e231416c88ce800b119c21e4003800a000a03ec0370ad901e616c87c680c325dc071893d025225a40308991123e01340f38399074a0d5c01b8079128e01140128131026e256420a807d0c2e0d2c3348365095e210203ec5290a46023c0fc89990b4e19da03cc0e3127a0e9442d86570d4a0eec233899e80c324f41d2897700c2251c03c885b0d02195c35283bb034e05f422f8999131a0ecc4bf839313e901e64bb804712c6194c32b86a501da0ef2030c07d008a1324294852300c2078c09b85a305b5018626480690a52148c140828312de16ac2ce8061047608e4411883f05ae0b543d180790fe901f602284c900d214a42918281050601f44b785ab0b3a1d1c030412981c625a44bb80551255038e4b480e3025224ac04e84e9133200e44bf412992fe247c4bb804f132200dc01c8999097e1f7c24582c10d1e1a543d0834b0c0e1c5c0398c1b06ca063c163882d023604ac0e383d108e20674079896310f2251a092c7a10696181c41640e392d2247c4bb823f001e012c4bf8039133208241db80e31256013c4c884bf09fe122c160868f0d2a1e841a586070e2e046c0958775128d038e4b4897f00722664104839f0096003c48f89771236021c04e855d1322038c4b181df1101038e01b83570a5a148c117823b02de194c0b281cd08f6193405684890d022324191819f03421a342f781ff01c61f0a076c50b133d033e10483b7097e13fa066c6a502f9025620f826880ef07b4012405183ca06c4242883506220052024c47b05a100e61ac803900920274022807d0aba01444e989cd13ae07442ce89190dc60e0c3f3881513a9014603b80490072011404e855d00fa0ea41ac809515e62b9c01b8051159207240b280cd02ae2a92066c4b903e202cc0988b0b171609b41bf85f704e101460248039008a02742ae8af3132a01f457383a909d62f2c07481df02620dec1bf8381154a01442b886ae812b01dc0248039008a027403e8095019a134c56f8473157d033628383590dc61c543f386a9077e03340f88a9708e62a72066cac708e62bc204ac077009200e4022809d0aba01f41ac84eb179603a40ef813106f60dfc1c080cd024a014423881d115be2a6c01b889d06c901460d8823d00d61b6c00a81830f1e06241008259019e0dac04a816b050e03b41a983cf0b520142092c1d112e50146028852f0b82163a066c359075200e4024809d008a01dc258850703be2f2c09880e906f613f4066847111c21b8c3f38a9d006e12f2066c1b10f1e06245c3816303e61f345544077809200e4022809d0aba01f41d48359024a2b8c5828bcb023604c41bc8aa0809301dc4da89d3007201241d489cf009e275c0e285950199012603b89b513a60ea44e780490796033601e851e809301dc4da89cf007a273409489d7123e248401c8359009207840d884850312099c0158853019a2752094c077136a02a602789ce8123246438a86a90de501de03b8039012202a4094816d03322bcc0e581c5158106660cc81c5039608c44b284c1084906660e3805307520d644c9898f078206c40cc84b9084a07ec34084710cca10a4456416d82da116c20a8beb13fd05b61ac88a104dd04a605d825b142a071450380bb04b605941d48359097204a45f589ff082a19a43da868f0d460b0427983bc8253116c5098669111102a6048803909d6098c13981c70152083c02481b1047a04a4242883517ba062436d88dd02da05ac24c84ad0b4e0ffc204858310fa1b5c3d6813c84e7098c505807701222854497892b038e00e41ac81c9140e012424281b1031209bc01588a1019a116a131c091007202ec03b825b142a098c503816514160ea41ac815713fe09bc1ac864f11420fb420682b308b509be351810f1431098e275804903c212140d8818902da05ac24c84ad1432100c284846711d5096e018805307520d6432e80730c3e182430687a10d1a181435182c1094201941dd84ed01c20a7c33280f9079211043128b9307c5024603b8039012209bc0e9826f0a0e12c41d48359141a00dc0e68a07036207ec23883650d121a0432b8715112a2192048c09104b6098a137c5070962096c5068037096a12f45038471036207ea048c1d30121096e018876e80ef04945778a11009e2c1401c81c5009e2c140188989130a00e43208ae3158a) (ReplayFast.packedGroup 6 0x122418683130a8e202c42e88590b2e0a5c0ae44ed886a05644f582cb02de095440584e70a6a129442c44e7949e00ac00b84e683d305644f58435149e00ac00b802903d2095406c83d106ce139e0c6818b038e06740c789b886cf29340ac89eb007a105c23883670d16184c02f807283d3105c5298a4d06be005c0148a4708f6214424485530aaa03620acc435082e294c526835f002e00a40ac8a4708f6214424485530aaa07a438f8a3a83d3105c5298a4d02b2291c23d885106be12242a983d9108d056621a8a4d06fa00ac00b835d184607a409b8a3b07b2211c1ef848702b110d620b85a9078d08fe11f8a4c882f292420b838f06fa250449e843508870fa427244359496105c3f0838f06fa140c0e48a46882f2934205c40b14910f1e5258a570b36292c5268a49078e08fc529840b83ce01544f543c78fea0f1c0e88a52878f0e3c1be84e486ab0e3c08d8941127a00fc09a8a3b000a0fa4273847106aa0f1c52a43e98b3e16841494355949e0ea420a8a4d07b201041aa886f06cd0f1e20a8a4d07b201041c78b7508e20d9c3438b7f037610ea11fc04f13d6071c0ef823f148d0f0e1cc80450262309417680a4848f1a1c32b8b7f0d4a091c21a43c18d16181c3408b69082d0de61ec8357086e1ae435e86650cae12bc42084f885db079c012426d883e044a132c6a702f908a61d9868106f2048a0e0c09d0ab906e6183834c82d30f041f441238d02195c36886a508be018a05cc0b9037103de026826d0c322f7a049c0370fa21d32002ca99138e001454e401d896607443cb4005845227fc550895d12b2001455280931486027400e8a97081608fc25a8a9b154e078c05fc3b7024500760028aa5045227fc0498a4309660274550803706ae25744ac81df01d20dec00e83650d121a0432b87150d4a02fc5538209035102fe1d1850701ee2cf200ec22913fe024c521809d08e200741324093800a2a945508037045227fc4ab895b009a024c5ef86170c32193c1a586050ca60d943a68a9708e20dac0ce804703be1ecc0c4409395420014552804d045227fc4ab895b03e6024c238847b152e011c0ef81b1181606240c1816303ee07e40fa8aa7044a02fc0b5837b07022a7c31a86010d021dd442d8a60817f0cf41208957006e0e944ad836b009a0d5c08d83031536070460d81690c0a17cc3a68a1d078e02fc14f85f882d319cc0b441c18d12195c33a81698d4a0bb426683bc81270e94026803706ae0d945f886810d16195c5b486070d4a02343a68bfb064e037c0c8829f0c4218e40a384b308862492002c22913fe024c54b86e7013a290c00281f90cce2a9a002caa1045227fc0498a970dce0274521804d000a0e6426480370c2a2f7c30b86190c9e0d2c3028c1b06ca1d34281853f053e12bc0b481c08127001411489ff03ce0e645508093148602742ae800f04be09965538039153d024e01b804d01262f7c30b864f06961e041b28bc3154d024e0fc8aa7097e2dd454f847106ca1a0415382650c69001611489ff03ce0e645508005010622d404e8a9714860e9413686a509da0eea002c22913fe079c1cc8aa1006e0014270867708e22a9c1b286570d4a043c554400582362a842c8809308e212141b28a970d0e07245bf8a9b007e298455483d90009024e0f3839915422dd45538093153600fc53088a91551024e0f3839909c6130c16581c90276024c54b422995420f0c3d0871700de08a21e1caa100de0f0c38b822984522a721e1c603153a2a8402a860d0cae00c41b28c1b0d461a3c0be8a9f073e00e41e144ed88ce2aa2132c3b3154508a64ff803d045201cc1f587a1085e1a8c0318a9e84532a644ff804f0b260fb401081c504c9024e0f082bb036207142fa405f83a6294a00ec20900be0edc0d884e9013208ac007801d012506a65c3805d044e08a40d444d3865e161a08ac34d068a0ca408a44cb86222ec21a0c30306810aa62a58c2a84c3152c154826089830bfc5bc44bd83ce211225bc1d1047d0c861c0807e847f059423d84b30ca60a145bd868905b20c82080c1cb020108ee11d823f083e304212dc1ab04b6240a0c7c03100e61e940c744a196ca2f7a1b5c037009a0e9426783bd0d2e09bc1bb86a103220a7c5b4836b011a190c248c32701be191a083c1070f8d12360268bf088b7119c577444b88ce118c581444189fe16f221ec26507d110a6195821b06a1109e52381f91595102e54b81cd154904ae0958a0c87db1c2c1f6416182c229c21f6cba313e104ae0958a708783074c1e0426f874a09ba1f4cbad140d0a36146867a805b22ec0ba88b880231e54008802c87cf2b8c096812714cd056e196815a8543064437c82a10a6e2efa1eec03913a10f6e50b8039141d0f565738be715c50f3e2cd879d15cd0f2e0e88a26877f10cc2188862858b160c16243b985421922066c69101990e7623280a484cf1a0442d40db873e00dc029806304ce1a8c35086a506961a3430283630f86019c1e980e1053e12dc1f1405980b20eac06d42a7874a1a0432b8b690d1a1a945dc8bfd088e0eea0c0c181054d057e1ec8b3882b3155c0c640eb8de20cec0ac815f0b0e03ac08b4393861616a2142c04312850976229815a807f04dc01f420b850a09dc0da408b84ba22b410587a101161a8c031438386961e221bcc3910c6909460e687808117))))) (q (q (q (ReplayFast.packedGroup 6 0x2140e589348077010c1c78385007609f414485630aca26a45b689ab0a1222ac45185d1069a215201dc157071e0df42818043007601245908ae3145a079c27184fb09c9012601d838f06fa140c02180cd03ce289c0bb84df04220124109c2210e7d0126453841710aa2d3402442118422129420b42118a1228c41c783850426088427f849b00e505de01d8043019a079c515839f144e0e3c1be8503143e055c1c284dd08ce08742848a3102ee084c27384ff13da122c27a86910c5105de5138a1f038e0e3c1c2849f059e09144fb843b0a02022410882cd0f9205dc428443b871a005c014857d0dfe208416680d90876213224fc04317622d34247c57d08690b3e021848f101508760e380431126087442a82cf11461744455857d0dfe2ec4166881a859f2d342a2881b0526160c166421d843a11bc3e98177103503360ab838f06fa140c1ae84e309ca127c2c184f3019a1fb441b82cf05aa2154237881a819b0e3c1be84e506ba138c24f857d0a06005c1c285090a1a1404066849b09da10d410d80810392287a286c38f06fa13942718503164a13ee0e484a509d900ee01d84f386fa02ba01dc38f06fa140c01d8ac089db0e3c1be835d09c6118c2be849e8077010c22d81d500762bb4577839f0d0502ae1c7838d055e02ac1a64417882e229c45185dd10a9139e00f8385042608845c3449d893a221c44585d9110513063d1879b0bb21e7a24ec49d114e1794457449d8bbe176c45142cd80860b343ee88370baa179c42185331075123e2ea85e7104e14cc40f44878afa10d445585d11145118e3fb87ed0b9a1fc221ac4350baa179c4594443888617542f088b6888722ac2e588a688772d7c36b443590c2173442c4417882e21742ec8858882f179c2f088ae85bf179c44340738e8617643a3404395ee10d45888add071e010c1be84e308e20b7c01e807306ca0154340868d082d01ce16f803d071e010c1be84e308e20d943458613090a01cc0e58b28886b2bdc16f804f15b90d561c6835488672da434681668087071c58484330085048e2a8818a8087048c50c8b0115ee0e9c02144339612071c16f8af717da18243468add082f2c041c783850072276c58982c109161f5a16fca190247048c58442d786fa005c040807f0aba309a0c0c82b0f0e0b7c16b818110150fce21988468707185c1c1861882472bdc56e801707e6157404e81e7071e0df44ed8043006e048c420836482472c041c68385054e048c586440b88161f74173883e88170b5416c87f487e72b7400f8b0116220fcc52b825f00722c4a1f9c40b03f22c4c57b8b0115ba0e3c0158017070a18d4340865307e62b32205cb0115ee2b7401580170ff2193430b8acd06960fce0d881df031211c40ff89da87af0df400b8081060e01fa045c3ab01161bba1e3c38f06fa079422142df8f0e20ac16f885c874309ec1f94367940604844fc43558052044c17d8118866b103c2318c168667253c27c430d8afa1eaa171c0c704ad0a662be830b10410a5e3308297025a27c214bc66114150a56196832b0131092629e81730492197c61b411182220ccc260426596ae026a12bc2951869031606480c50ead08fe081800483df1dcc3bf81770f2907a65008a7083b31cbc38284c482bb157c0ca8490819b12fc27d404b88c2103c1d08209076e057422781430136012c066836c82bb1b1c1324159920a241c2ee88f0823b0cd4164405f8a122b72021ca49008629341be801700be27ac52b81e3010a04d409b8a51000a1d6451d404382b211c408e8a530086293c1c7837d002e0e14525815d00be08fc4f58081043629440e881bd093a13fc52a415d869e010a0acc11d14a605740ac8a4703b2292c0eb87e9047e29220ecc159148e057408e8a531492017c4f581e3039a1fa20aeca4d023a294c23d8159148d04760ae8471023a27ac0218a4d071e0df427184df061207620aec15d149a04744f58043128224f41f481d980aa0d3a0aeca4d023a27ac01e83650d16184c1c7837d111a139208ec043023a079c0f6834e823b005c1be808506aa005c1be808100862934527838f06be0d741c28941127a0f1c52b834f043626e452884e3006e0e7c238854d072a14bc284857d0a022952021c04314a102ee1c7837d03da110a024c2e31035010e08e8a4d0176291c02183650cae1a94527839f00920eec37985eb14ad047605d8a47149a11ec5298471071e0df420584e2817702ec52481df0217017c4f540bb82b2012405d811d13d502ee4dc835d06be24f44a08485090e14bc2bb8a4d14a611c40b78a4f006e014c1b2868b0c0e019c14c80bb07be057205dca4d006e293c029801706fa0d94345860700ca019c3438b7f0d021a345b38085023624ec49f80bb026e04c452580050b3a105421d810b07ae0f4c07c86250c562e4c37a81ef06de123c0d2415d949a00dc527805308e20d94345860700ca03cc32b86a50d021a342528a51073e018c3e1845f0db1056608e89eb149200ac00b81df0fd50476524805f80aa2932024c38f06fa0d7c1ae8385128224f420b843502b227ac0ae8a3b0092076427382570a5e017c3f0830d0f0e0afc08e800483b3057451d8a4d07b20d9a024c15d147605644f5841714a629340248a4682bb05644f584350596105c5298a4d06be02ec0f484ed148e11ec0ec88510fc2) (ReplayFast.packedGroup 6 0x17842f18882855305840c2811b06fa005c014840707f6034c13082a9184607a20b0c0430022058420b42fd871a00a408b84e7022505861e5816105fa061408d803b06fa005c1888b6101090c46014818502360e3401d82f9022e07a217ec03b030a046c008804306fa005c2d4830f04aa098c04280ab0ba21f82131c2390aa208741be8017061e095404280ab0fed05860b081850236005c01480d90a9e004401d80430b460ff42be831104c621320b0c185023600ec1c6837d002e00a42d4812b010a0bf40b0448782360df400b81e9010a078c0908ab0886b046c1be801703d202140f18a8485f315442c182f90b490f2e0218185002221641e5811b00760df400b835d0b5210d42a783df07fa0c3c12a8085090d10d601d85a90086061400888590796046c1c6837d002e00a44518435162e2d7c2a8811301b2123c0f482fd0109123e08d80170052036408d838d0052058608b816087970f2c44342e585ca17ac2ea888e842300ac00b82110319121e05587f085bf0f2c16f8882879717ac2f488a286230c4444785d1110d0c462f485d711650b9645585d71105098e2e78860830b0b94008803b008600ac00b83cb087a21742d483110626098c0c2818d0a9a129c2d1848f10a9098e008843d10ba00ec2d483130fc20c444058263093621421e5c43d05ca004401d80430056005c1e584f30b520c441898505031a153424385a28a0b00ec2d483130086141456081cd15e514163f885e70fd913ce1e580110913105c021417386be05cc0ba88231136155424443cb879613ca26ec35f09b913ce021840309bf222c2f588a689bb151c24443cb85ca00ec02185a90a8a0c4418984dd0796175444985d50622206c2ea8311062600ac00b854509ba06343f6849b82f22b021e5c2e5007616a418883130056005c2a284dd031a168c2be87f7104e0f2c44f84cf093513761af8489094e08621e5c5450076168c2be88aa85cb004401d80430f0e0b943cf83cb0bc6175c3d187a7093f151458b43cb8076010c1e583d70f450f2e1e5877f05ca1e7c2a580110f0e00ec0218b170f4e17543cd43cb8f220b943cf80110f0e00ec021838f06fa005c1ae8385005209041e5874f01a210f43d185a90a8a0f7c2d18b170f160afc2c187a7018e0c542ea8a8d14ca071c20a84390d8212cc374443d8076102e02183d78b2e2bca1e5c2e5080e1e7a172c0110f0e010c2f3879a8427228c45585c5114d055e2e788a282470fec069401180762b44008812304261fb40ab822303620f5c05541578fda1f4c0ab84f3103605cc56041578fda0e34015802905de0c0c08b85190f3602ac17281e882470044568803b06fa005c09187ed02ae20041e5808104461f4c20582a5069a0ca40db883688171fb4279881b02e62c8c0e88b1882af0044568821b0e7d048e008821315a1012601580170a9a048a008c04915a200ec021838f070a055c2828b6d063e040c00882af0a8a0d341498309061615f427985190a02098c10b821b093d004602480430076141418f810315a20e340158017003e00a420582cb06120bd418584f30a32045c22d8263087a137c3bf87770f3e00440bc8534887b09ac21e8790881700ec2d4804884d71f942f287f082070c145c140498076010c1be801700920a94282831f069a0c0418180850206144c28f825502d1040e0148049054a010c01d8505063e0d34181838d05de045c1808385071e2db411c8ad1003e152c149858f0b6a09ac27480eb0e4e1c843a3872d0e4613440818ab484d70a941c2838f085218b2055c5fb09b90126055826b15a2010c024850b08160c1c28981cd164213ce0d882188817010c024850b01562b445718599104622bc2e688b700e6088437f840a8093010c0558ad10092010c01d80ab15a2144c29284f2863f0e3c1c2832b063d1496015801703660d240c28ae703922c8a279c03b15a2010c28280ab0a260e141c7826b09e605dc28081b7065e0d34179883b0bb220fa279c21b00e5127e279849e815709ac15785630076010c1c7838d02ae116c29284690ae60a4c05582f30b1e16d4282c5290a1614145a14529968214245a2452595a2010c0158017003e00a444585c7111e0cbc1a681b905e61f9441881b70ff6086c365449b82f22c8a135c49b04d6010c24e83fd0a3d126e56885190086126c00b80290a4a036420084c109be1272292cad10a32010c28f81e90f46177c203879089372b4428c803b0086005c01480d10a3e09ac0f487a30efe1d3c2ef879107f61e2c0638597151909ae1578563071e0e341be838504d6045415f849a8a3f2b4428c80430256130228cc37d002e01fc11080848a271fd4286c7f10bb21fb227dc823176e22ba27ac83b047e1ee2279c5fb0e4d13b61568ba889cf114c37844df83d20ff600b802901a20ff406c44dd945e072c59143cb966a074c1e5449f843228bc591843b03961f0224dc5730525110640d881f0b9a209a21dc51902e605d440b418b8056005c242818a859f0fe4434403b80762b42144c2cd05121f62166c7d305562152144c5d90fa9065e0cb8440843b15942be82928423129c0c241779002200c2ec880680930884039403b80860e3c1be85030076012415983c680930e3c1be81e509ca158c2b289a508c60124066c4351156228c2e88854809307941be80170616)) (q (ReplayFast.packedGroup 6 0x1e1a0cbc19703d6029c05d4197871e0e140da820b032d084e0e3819d04ea0a0403089ad124606d40f5818f126d07be0a0838f06fa12a427181c707a207641f582750502018449b81eb0369050610981410812062e202804309da06420a0c141031600a42b2857d03d2005c06b838d02f208fc03083e9047207bc01d8acf024e2cdc531423f831615942be81e902f200a400b80d7047207bc01d895105260fa41f3854500860bf41a78190847302ec119c31316b5062e01485650afa07a400b80d7031616440218b1514fe06de1ec885b08ce091a0cdc19b14410086014838d0ac615141af835d0a5e160c08b83e901760abc1a784290a32300401087770ef606dc3c141b9871e0df41c283ed057e0a5a03bc13500ed055e0ab88b3037222aa10ec0cd008505ce10e888f02e61efa10ec21d0f6211143d7421d8892113443842178322010a0f4c35f06ba07a2109c2b303b1084603980bb065e088461382f107421e8c17e883f047e09743de41a3893a010a0c2c54d043905062a682b30439031e1848c008177010c0c281410176005c01482110e621cfc39581a30bce1d0c1fd8545080e1ccc10e871d01ae031c4a34211817608e42a8821d034507a611c85510a5d076e2be81da830b0614021419185be213442c85e510a906160c2873881a30344172884c830b050439885eb0e7d050605d8141030a0df400b807f069e0bd4184872d0e4e06440f48351065606dc39441e986120c1413e82ab07d208641264191830a09d413f835082af055c2e985cd110d055e0ab8882830b07a40c2804303221ce20f4c2b3017607a42a7821d0e9506160c28733028202ec1c7837d06ba153c1ef83fd060a11bc28185a8828302ec00b80290616010c1c9814105ae08442878c05069a035c15782990e961d0c2e6873e84230c2c1c68329065a1b5a0f4c1850e6507662a7821c828302ec185839305ae05020dcc5cd0bca223a0c2c0bb06be00ac00b835d003e00a402181a30aca15f40c286cb0e7e0acc2f2852f0a8a1d0a0c2c0bb03462d7c39184510e6a039419785c3087e15f42b2818506be0d74159852f0a8a0ee43a141a380861d2c0d187390e7e173420187428347010c0c8c5d30e7d061605d8725030a03ac3a5873f008617342558742830b1c9418f818505560d420c2c38f070a085c25184fe82ef20dc2e68842815702ac039885c818b01cc06288b682e7111c43d416182de05ca068c45f01a1048e2ea8258821b00f41b240eb865e16b2039c59100e5000e1b8869c8003000400140c996ce0432061c359107902ee3a380738086032424e80c903460314021801f030a0cbc1f780730ab6176443b80c30176206c091850f106e130417e8233080a1d9415180e1047e1edc5f9845309d603ac04384e90412088c0bb87d303222f1a05dc0730086176405d84050ec902ee0398043018a03240c285d903460cbc0b0834d0596076405d416180e6010c06485d90186068c15682a506921d9440d84c50e0a1cbc05d82e70a26300439f40bb85c60b3a039c1a3008603140648185065e02ac45180bb02ee05841a7835105960a4415582a50512207c12481b90a2601cc0f680a6837303240088043073a01ca0b0c0c90e86010c06480bb02ee228c062818503460e3c1be8160817703240d180bb04361d0a05dc0c91146068c02180c5030a0cbc2b28011069e0d4413a8073014e029405d827082c3088428684e509a206e40b0832f0b120b2417982fc83731bfc57382dd1075030e02185d9034603140648185065e02ac1a7835105960ab415282cd0eca206c5db84c50a261c14183872f0982030c12b41859166176445540c9880603220bcc43b0f9e1f140bc87c0819310240d182af07fe010c06280c9065e0d340158017005206140dc8303060212ac25280d3031209820dcc8130bbe206a0c2c24103460abc02180c501922ea42b1832f069a0acc1e380170052035c0f488630ebe031c1df85970f2206e40c2821109ba2a0c0bc887e83d3177c2168868828b051400241a3891202ac02188550bbe100c42641858fca177c3f640c99156177c44740c5808616bc06280c9042505860db883a82470a9419482ef069903262e685c7115d03160218403018a171c2e48882818b229c2e9888a8157010c188840300860cf420b403b818a203c061875c8023010c06480ab088602ac008803b00860f5c42e40d185ca21842e98854815705842a280d10156061408d801100760e3c1be83850b52168c15f8583062a07a40f18487150903460558161030a046c00b8029034502ae0b081850236004401d8043071a0df400b802901a20be408b85a9061e02140f4826304aa02ac09187e10bae1f92091c0170052101c09140d18086032422181610ac608e42a582930192061408d80110076010c1c7837d070a218442e85c9109a0aa457982bf0b321e72064c161030a046c008838d06be0d7401480d101922174170854b1742045c15484311099068e0d180d885c3004406880c910ba05840c2811b0076010c1af835d079e0c5c5d0854907e503460b0803b093d032601d840b030a046c00b83cb00520584068840101b2208c43682e101922a1c217888b05fa10d2068c43d030a046c1e58017005203443b58823018629c21e5c161030a046c021838d06be0d74014854b1742045c154831189be) (q (ReplayFast.packedGroup 6 0x11ec32986890d0217dc5b480ab149e0e940268093091a0234047819f0342037c193861d0cde05940e684b30f8e12dc00f8b9110e902ae4c1807303c612dc570409b80ae2b4c2758051158600d44c1898112fa01842648399097e079c271807308e2293c576848d074a01341ca836501261a0432b819f03422da4352808d011e2fec24886ed04d1015e5768aff15a60124527804d00a22b0c02b806f83f212843c0405795fe2b4c0248a4f00a22b0c0fc80f680a32b4c5768051141e013c57e81e103620aec076848500aa21140248aff04122f44112832f02050146576803700a22b4c57e816f130225f402b8aff034e01240448a4e80af014456981b103be2bf44c1806100e6293c1d2805700dd022602683a50d421a945b48605011e02343a68a1d03ee07d406f875480df01bc1de4073813a02fa037c4b303be011c576803706ae26044be86a30d421a94327834b16d218141b1836508e206243c7816304be293c1d2804d0d2e09bc1bb836b0cd20034046822f03ee07d414f87c7078a037408285f080a300440348399090a07ac45a8ad303620aec422805111ba030202bc50b1601012601c8aed009201cc01c803700ae077c0f38ac3096a2bf202bc09d00ae00e40378afd0ec212d42388ac301d206c41bd878f170d01be04e86e70aba2b0c007822702ca2e1c0ce80ad08e212f2024c4eb009201bc1ed404980720e8c04e8aed09720122037c06f00e613ac1ed803903a62bf4576886b14e602240e58ac2811307140e78ae080e713ac1ed80390ec61e843518072810b00c4238836515d901ce0878b0080af00e425c820901f607cc576804900ae2b0c3738afd09fa2c0202bcaed0a2212d43288afd0cae1574022815280930d5c02b8ac3039a072457e8ae10732080402481be80af0d5c40e86e715fa07445708793009304d453988050009010e1ee89d880770edc25f80ed041214042be81c5176100ae11a82370bdd007e25981650ca61a2434085f70cca041c2f740178022161c14185be8023004400f8017015500a61cf806317b20db200bc073002d008637f8116802f005c00f802107fe22ba010c56b00760fe400bc33d003e00841978017005201240158351069e010c03987f5054a0aac14482cb09f5012600b803b803e068a014c017003e02ec111821b044200ec0398029115d005e00f80210aca01cc31382b3053a102405d82210fea00ec11187d902c2086c403886d0ed6005c14f8c370c8a1cbc0f888230a960c0c149851903721e8a01dc0bb071e0df411084e4805708441a740298fb221b440387f502c20a82010c01f0189005e00b80290ea1007e01d801f004203440214021805600841858c07017500ae010830b069e0acc010830b0176007c01d838d06fa00ac00b83850052088402181570ac6151415783f507fe12941a28457017a06240b98ac702de062c23781788043007c01d80bb06fa005c014804302ae03442b18545018e0acc14983ff0812021406981b90f4e1e442e9879a803f100c01d801f004200a4202801707f2034c2ff821c804300ec0218403003e0e341c283ef08d211741a080cc803f101401d80bb071a005c1c28029003e100c1fc83ef01ae08cc021846908ba008418580cc80430444021837d015e110423182d502ee20ea00fc043003e00ec20180cc803f0e34014801f0d9a045a00fc37d002e02ec0638085056600ec1c7801f00420fa41fe892f07da015c27140218176008406380430882118c16280bb018e0df400b8085015e1e6416a8782803f010c05d845f007616441c7837d06be005c00f8385010a029c111821b043214040c581790092026c20183fd095a126413c834505960fb40da819a809302ec08e80a6807702ec1be802b002e007c1c285650afa07a4044803b00922d7c0788393056602140c280a7031a088c10d81790136047602a8a0681e3022407882cb0b5103c6024857d007615940f4814101e20bf408e40f1828202242be804917ea2d7c2b281e9071a00a417f811901e204e20a0c043011215f42b281e90b4a2b9c571854d061a065a09cc017005204e420280d681e3012402183ef16be117c01d80890aca15f40f4859106fa005c00f8029010a046c23485a9162e15cc2028141026e148c2a680f1181606442dc81b503022c1423d88971126179c42841b5832e15e41dd86a30d7606dc21c841514d1065e28588931146206c23d8534832315945ac85bd044a0ac40e14049809212ac05d80890282088c10b4141873a02ea024c0890afa01240a08043007615942be81e9011208641be80170322065c185808502d1065e13587ec83170d7c1b4418195022244556411d823a0c520a0c0890b5100ee044857d007601262a285a2807700ec05d8089073900ee02181c7011215942be81e90b2202ec00b801f070a00a410f8221042a0acc0c8829303b22d7c024809b00aa101406b85a906aa078c18981b500760d9c4f984db13f502262b280bb071e0df400f838501120acc1e3818503b6138c021822103ce08540c88b5f0136027c05d4089871e0df40a084a3095212ac27181ef0426062c2b280430afa0a4c298838f070a0fa40f480170052035c11c819704ee0a4415585bd0b86064427f845305fa02240da84f50ade1c342fe818110d21d9440d83430f6d06062f38181159d06d63cd879f0bce) (ReplayFast.packedGroup 6 0x1a945b4868d0c0a1fe45dc82c10f86019c0ca832701ca0684310866b0c721b84249846d0cd22cb420a81468007014402f801d073e00640018af3004603045298993006a014c1cf86a30d421a941a58b690d1a18143fc8bb905821f0c0338065032a03940d08056804726541cf8061013a0edc2408073012e071c0f18ae701820184350807d019215d43d68004800713ac0018069006a0e7c03081e7073219dc5ba84bf08e201bc023802300531d041dd40238022014c35086a50c6a00a430283870766008c2be8067033a02b2037c03500a60e7c1b28bf10d021a2c32b868d0c0e1a9416087c30976019a023c97b00e6293200cc05100be00740018047003a00d402f805100a60e7c03780670c061804302834b16d21a3435280af077600640b3809b1499006657a8a5506ca00641b1406f803a00d40288053073e068404680a30776119c589806f03f203dc57b40a380a60e7c1ac86a30d421a941a58b690d1a00ac30287f917722e9c16087c300ca03940ae80a315e9023602f8051073e02341dd846714ae0124589408d803a00d402f805100a60d6435186a10d4a0d2c346802b0c0a0b042af80af149a023452a40af8732079c024809d15ea020442d804514f5000e01a805302521bcc1ba86a30d421a940d0834b0c0a019400184eb073e1a343e180e116d2067424580af15e6079c1cc80cf0cee12fc52687f9005218d40f9857d076602b63f9822480af2bcc4c78a5301421fe45dc84910c49000e1cf86f30d421a343e180530d4a181403280e116d21a8c1a581290abe0dd41ac802b00ae00e45d382d10006293202bc0af15e900a60298b690d1a2f7c19282c0803b00a402b8af3017600a402b8af3003a2834056860b00a1015e00e8029141a2b0402f805100ae2b040628af50a122bda062c1e1090a21140d882bb11ba12fc01d809f149a01c402c81c51749015e0d884850dee04a408d848b095a10241ff887d025500a600e802900ad022619b826480af017c056805100ae013c04480bd8a162862044c4b3073e0d64379871b0d46022406d40579326263c50a83e5084900a6014801d015a017c02884c900ae031405e80390a12015450c40c583c2121442282bb036212fc01d809f00aa01c411389eb038a01640ed84f68077078407682bb036200ec10481ae817b132450b8997133602162128467162500a600e80ad00be01440298a07009e015456480491596033c24582c100521a3c3d0834b0e2e10bc1b140478d3e2c3a00ec08500be014400e804715e602ee2858af68163077c104809d076e06a2023c05100be021400e80470a0e1a7a023c05100be021405881b1003a077c05d80bd008e0312044c34b05721fba023c50b03be06c405e8037008e014c1cf89a1133a295c04483bb0a2e08a41b2836310b611c426684cf04e610bc53e8c0b030607ec300867104821dd457582eb02620d82062c037073e264c4c78a53011203061f283ba817b082404e822681772c3c019c50b162500761cf86f30d421a343e18b690162077c0298359036202ec579801d15ea00e425887e7149a1a5c5dc871b0cca07f40728147082218e435883e2803b25d44bd86f30d422da4351865b0252157c0ef839f06b201840398a4d003a1fbc0448bb915be103420a80330286001414d8a7081770e7c37986a10d1a1f0c35286050252011c0298359006e0e543b682c706ea11c414f80e1032606240d281630c9617f411780f881632b2456080b10a162b32058c39f006e1bcc0948375072a1a8c35486a10d4a064c23b834b0d361a3430289df0f860b1c56680e1053e165c23385ed015e16c406d4085810a0e6402f81e700a20054560839f006e132402980b108e22fc41b286810d16195c5b4868d0c0e1a9416087c300ce05f41dd80e10326119c28a803902ce291a058c03712ca25841cf8b75159600e42138a470ff2022430b809b0775021602f84c900a2021400ac8b50732079c28181b1057612142618014810b0214560405f80a2017c0588ad115b21194239865314922b6c153822915ad02c65688ad908ca292441c803712d6259c04486f2815f22141ca405f80a2017c5048ad112d6259c264884f084902b601880371419017e02f8051015a00d42758053073e2b4405786a30d421a941a5868d0c0a0d9416087c3058e019c2d980e103421ada057c84f077502b63338abc80bf017c56840ab88661a02049c1c700dd017e028809300be2b6a04dc34b05720b42049c6f302521a8c35086a50abe0d2c346860515b6259c046c00305a1021601b8056802b132c00a4057873e1bcc1ba83950eda04a435086a50a7e0f64235868d0c0a11f43e182c70daa038414f856080a32bb40468a0f00a22b0c3698afd15a6015c0e381e50ec62b8430787a1025e2dfc351862f1601015e0468a0f10d629cc02b805115861b4c57e8ad300aa033c24b8495076e08245e8898300c2072c1f5876307a2183430787a10cae2dfc351808502fa138457d85910afa02d405885b9160214bc147846704a603f44128318811b024c57640798966059432d863d0c9e136403c817e801b01341d2803506ee09bc1de8697033e068435186a10cb6193c5b4808d01be0c9c30e8165039a12cc3e384d709aa15ec29d84750d920d6c00683cd0fdd024e04d8afd00ae2b4c0288ac3006a26044be806106ae)))) (q (q (ReplayFast.packedGroup 6 0x8c03082b30042000c52880230006010401f8aef00460e6403081e70cee01a45ba854d056612fc23f80150b22000c028811b05da00bc53a83d916060cd4584404180062bbc030802303ce0e645ba847f0cee1534159802100820f0c028811b0e7a2cdc2118421170214ba028c023073201840f3867700d22dd42a682b3097e11fc00a800314ea0144031404180460e6403081e70cee01a45ba854d056612fc23f801508e201e430b834b03fe00ee00189d280470184001802300ce010401d89ee80830184011806700b207140204059897e008c03081e1090a2114043809f00e22f8c02c86db065e0d32033c08100460184001803b00cd008e037800300fa2b1427580030046274a040c06100062bbc02ac08700a901f60018aee80f32ee40a2807380062c0a037c0031421019e02a8a5e80630e1c26985008047072c011803100a60d645f6818f07d618340d083d30c0a195c163810d02e217cc06e80a10c4a0fdc5c985b306dd01964aa89510a5d018e1ec867716ea1644238833280c3000c56a405f80062b12028c40f160501060f284bf000628b44fc804107b201441d983891466164419a8a3680af02cc09980d880a318d4133404b8b6a016201ac4c3006901261da81ad03660222023c7110d01010e259851a806b107400c402b841200ca013c2fb044900561d98011002900860f3802c802b0ecc5b68b770031000e00a800313a1007e08f8004802300442c0401980220e5a00ac003003200540548019002a2b440e984c908ca0e9c52440198006275c0018019139d007620f80cb04d9006600a8019003a000c0108055097e21ac4e0803d019e08241db848b0a0216bc02589d517d615a400280630cda083200ec003139e007400180151396007c4eb40218006010c02a401f80062734097808b137200ec021401d8006273c001801513920e7c00189cd03aa15a43564015802a000c4da4015802a007400189d11372009c4ec89cf1396007c10289c100a2216a00fc9b9139a008400f89d6804f273c1d289cb004e00844eb855d005e01144e083d910b602ac3b64015800600d44e8801d13720054013c9cf008e276402489d7005627240d8805110b6270409b81fb049e009a023c049008e275a024c1e3073200fc4e0804913b22dd423889cf00a213e2024cba70c2e0d2c42d89ce802b00d400189d1003a26e44e6801513ae273c010c9cd06b20e9402389d9005627243a2800500a2216c4e08131016605ac1bd837f0702008402c402b8ca600ac0244015806a000c4e8801d139e007c00a89d8803f0e640f389b916ea11c4028885b06ca270401783c305da001408d8415003e276a028c22900930a9c4ea4015806a000c4e8801d13722e9c0fc84b90c2e005432781dd1391011e5d386ab034d00d600e80a4805708a4329402987b210da00fc59b08ce1e345fd401d8006006404e804304be003c2ae89d7090208244e88061003a27340f1802c803b12cc0a1839f06b20edc3a2859d000a053c4ea840f08c22cb409f86c50d72113c21c85af02360c84280400980121d1200cc003139500360d981088007000c00e805f00a2003401a801f00520e7c00c4029873e283423d80bd0729007e26480288033013c05d861e801b0034001801d00a2007c01a839f0032293423d8243072900662758019006a0e7c329847b04520a9c1ca850b161900664bc8975003200aa00fc05f001a000c00e805100c200b40f1801e8067159c36f402d84be003c1db809d017e02041c08b6c803f0734275801f12ea2b7c016802b867e2bda00fc4c9006a0e7c329847b0d020e5434682c109161f7c25782850b3a0f52006c003003a00d40288053073e0d6400f81cd001a12d428381a7012206f41ba81290d461a84352853b08ea067c0d0855f0d1a18143e1806501c2293434b80c3005607f41e48186801b265c4cd8a550066003200fc003003a00d402f805100a60e7c1ac8049003e2bd2016c1cd006a014c1cf83590d461a8435287ef00f21a343028411082611e4160819900cd007e0e684b7003e2ba400281e3026a2df2011c68f024a1a52001c003003a01440118a15006a00a41cf83e50d0500a60b781688047017c001801d00a2008c27584bf0052071c023810b005a015c230841900aa2bc202bc035073e1a0c5fd892d12520062016c39f076618d430486a10059011e1cf80cf09160b0434786910f421a94016c7630776119c50c402989d600d40b7839f008e027c08583c1005a11c41b2897912ea0064014402d897e00d40b78053073e01845ee84e1108a18d402c86010d42019c03283bb033a03cc22f8227045a080c10384f708de076c2e183f507fe0abc1858459056a03540a583ed0059011e25f8053073e08241db80cf17a22db4245849705821a3c34a86910f420d2c30386a500ce01941dd819d01e6089402384e108e20d9422d8af6808f0cbc1db820900c215f423785bf01120d2402382970e2e283442d89f0808f15f441080d5027a1bfc07740238006007402f805100a6008c04f810b008e024c01a83c100ae11c41b2885f1419015e01a805309c2015c219860100ce0674113822d03e603ac5ef86190d220b0427888c302ea235202bc03506ea23040ba88d2808f285c02a8af48047000c02f805100920f6c4cb899b010a2bd200cc03500a60e7c1ac86a30d42) (ReplayFast.packedGroup 6 0x2c011801d0b72010c15e845d0b520fc4020400f804a00240078011010a11a415983b7002a082401980270062004c03a8501092e0e04010827706920a9400b85a9018a00bc60080e2804702ac02780ba8043002415987ad051e0d1c19486d70229005e13b8349054a16a4062802f00b2031c0e880c28027002400c83b7002a0cbc1cd8016801f002400c80110566004c04e8025076e0824019825f005a025c01382950062006c00781e30ef2016c06280210de2005c03d8116804300241db808508d214041c0807f0016038a008c0730142007c014808508d20acc065801100a2019c32c804b0b8615f401582870a9e08c2008c009003e0acc2b980110de200842dd85bf0056053429580b880431bc42ba801f0846008c5d780250012161415983b70fbe16dc24b802080230064004857308d2032c0428071013a0e6c01a8011076e011a01ac06300f100a600480290412011a014c0a108120024042846900ce014401485c30cb215f4375828704ee00542d1800f01fe16a42a7855100ad00ae004852f0f0a12543ef4027801209ec143814904c900960238008804700240a480b6804300243d68264803f002404c8039005602ba00ec009029e107c08c83b50eb608ec024801d05850066035800880170ca4179802e8007055433c40018002011403081c100110006001800100260b2c09d88b48003004c00a8003014a01f4060800500be007c1ab824b048a072400586510c4618fc000803a80270184004809d0112004a001c003018a0e642cf84c303da1392001c003097e12bc00480c50026011c004803b007e030403e8037014a021c1ec83a900a620bc04683e1004a0012009c03d0141000e0628009007600fc0f68015073201a400984e308e2000c1da801903760082001c67f00fa00dc0018005014a021c03981210a3a0f640298023088e20ba010c47f090611c4206841b00ca008403e4013801201dc09a8013037e05ec04e8090804300140908020801300240494025883e053c1da801500d611745cd80950232029c00d8399067200d42de4009810201bc0048027014a01f442d834b0135002600480c5026e01840f18027076201f401d804d006e00940fc808f0c2e0d2c07340258076013401380250152032402f4009804a009c1d88009015212c4051805f00fa1674066842b00a9028e0138009010602cc08d804500c20ec40b5837f007601f4331804d02860e0c3874009804a018401383b101521674051800880ab0d5c3e58054814704c405980a90596074401d804d0192017c0ef816b017a236a04dc61703f20ec4380809a804b018401380250075026e30b8ba70135009625c81f90762028c0f3804d011e185c056802500fa00141ab8bd4815b07e41d8804d011e185c1a580a510b601f2051c08100dd01560eb8558804f009c060404781460302021c41f02a1009e030807d00aa01f400a8061008601bc01d80a9017e011c0028415010e02b415980b50766009c06780d10d02194c02f40d183be11540d8852f11ba0b6a05fc0470dba050c0598131008a021c02683831771010e00a803b00de010c023813101660114026835700e602a41d7840f0e220c6a021c005009a0d5c0398043015102f61bf8b36808f005403e80a9014a011c01d8087087e00dc1d5885b017a02fc340868b16d2181c259808d17721fe450e80f50e99011e0528073075e0d5c207804710b5033e1d583590cca12bc31a404b8a42149a013c4c7009500760898119003a009a004c0090009033623d8bbb03ae1a12065c43f0079022e13c808a802300442d140c9876207e45b982508007000c1b9406580060192063c003063903160018ae28187000c51a40c180062c1a05fc003130902f600189888177000c51b40af800626ca056c003131502ae0018b548153000c58240a5800629d2050c0031611027e0018aac8137000c4f04099800626c2049c00314a1024601e8adc81130e6403483b5006a053c107809506620262041c127000901b62c5806c805f0b0c2c5802e80130744004406d8b1a0062031c063064623d201ec07300062bbc56a8469010a005458385b1007a027c484884b0cb223bc48382d315c60aec0f2806d158a23ac0e58a10807b103c0428357002a2c1c1d6803d00da2b8c041809d0111020e0f383990aba020c022811b06f229d2044c9d314a201342cd840f002a2c1c0488093000a1ae41e18543025a29d2036c9d303ce0e642078357002a2c1c1d6803f14ea026c08d81bf013a01b4528403d881e0214508803d0112005420780a1160e028e01c8086814328440428a51002a2c1c0af8a75038a0404562408981122b8a04fc9090f5223c204dc40f06f102262cd808881270ec45b482f7124902465fc861b071501b625c8bcd0e1101460b6805100da17a42eb891280db01440b688fd0b9e23e2017c02f06a601b400c4031872200c2031c5e100c5022e140808a811b0d5c402408b85160a32044c12f0d85021e0018af8810b112c28b8b0880f3242448385cb11e101c646588cd0baa2342033c15900ce242c2f388f480cf17842ef85d911e5018e2e385df11ed016647688e305b223a2028c16d171e24142e888f0808306ac12d823d02461764480402f8b1a0b0a012c04502620092014c33b0b850056001801515f1008e27c86bf005100861ec8332802b)) (q (ReplayFast.packedGroup 2 0x2a4004809d076a022c00f82b3000613bc147820901620034062800b0902050c01681c7014216640418713067a001c15b8004800f0ba43388b67170a1f1c0038165013d0036004809d0019003e13d8b6280030004037400b8032002400783b5029e107c012801504121204375867d0036044c03e839b00da) (q (ReplayFast.packedGroup 1 0x240238015000201f402780a8800300040378009008e0024001801f013a0acc00582090902097c04b800f00ba0a3c0ad833b0456128c03a4003804a) (ReplayFast.packedGroup 0 0xc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20455 : (runProg 6 (evenMask 217) (s20455,get4 s20455 0) p20455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h46 h52 h80 h85 h100 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4408 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1180,(R Z6922 u98 98),Z1180,Z1180⟩,(R u108 Z2265 108),Z3351⟩,⟨⟨Z296,(R Z4658 u120 120),Z296,Z296⟩,⟨(R u91 Z1384 91),(R Z7207 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u116 Z2571 116),Z3632⟩,⟨⟨Z618,Z5751,Z618,Z618⟩,⟨Z1537,(R (R (R (R Z7460 u16 16) u80 80) u99 99) u128 128),Z1537,Z1537⟩,(R Z2856 u120 120),Z3854⟩,⟨⟨Z920,(R (R (R Z6315 u16 16) u80 80) u99 99),Z920,Z920⟩,(R u101 Z1892 101),(R u121 Z3137 121),Z4142⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1241,(R Z6951 u104 104),Z1241,Z1241⟩,(R u101 Z2320 101),Z3407⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z4710 u120 120),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R u27 Z1403 27),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 (R u100 Z2681 100) 116),Z3689⟩,⟨⟨(R u46 Z678 46),(R (R (R Z5972 u16 16) u68 68) u80 80),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1560 27),(R (R Z7523 u98 98) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2933 121),(R Z3980 u8 8)⟩,⟨⟨Z1003,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1003,Z1003⟩,(R u37 Z1960 37),Z3202,Z4182⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,(R Z7052 u128 128),Z1307,Z1307⟩,Z2383,Z3495⟩,⟨⟨Z465,(R (R Z4809 u8 8) u120 120),Z465,Z465⟩,⟨(R Z1494 u85 85),(R (R (R Z7401 u16 16) u80 80) u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u101 Z2732 101),Z3747⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R Z6112 u16 16) u80 80),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1628 u24 24),(R (R Z7745 u98 98) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u57 Z2956 57),(R Z4038 u8 8)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z3262 u128 128),Z4256⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4552,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1357,(R (R Z7173 u16 16) u80 80),Z1357,Z1357⟩,(R u46 Z2437 46),Z3572⟩,⟨⟨(R u27 Z522 27),Z5137,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1512,(R (R (R Z7435 u16 16) u80 80) u99 99),Z1512,Z1512⟩,(R Z2801 u120 120),Z3792⟩,⟨⟨Z776,(R (R Z6293 u16 16) u80 80),Z776,Z776⟩,(R (R Z1733 u36 36) u38 38),(R u57 (R u27 Z3015 27) 57),Z4098⟩,⟨⟨Z1134,(R (R (R Z6848 u68 68) u99 99) u104 104),Z1134,Z1134⟩,Z2170,Z3279,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4426,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1184,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1184,Z1184⟩,(R u108 (R u100 Z2269 100) 108),Z3372⟩,⟨⟨Z317,Z4666,Z317,Z317⟩,⟨(R u91 Z1389 91),Z7245,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2592 u98 98),Z3639⟩,⟨⟨(R Z639 u5 5),(R Z5849 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1541,(R (R (R (R Z7467 u16 16) u80 80) u104 104) u128 128),Z1541,Z1541⟩,Z2867,Z3861⟩,⟨⟨Z932,(R (R (R Z6319 u16 16) u80 80) u104 104),Z932,Z932⟩,(R u101 Z1896 101),(R u121 Z3144 121),Z4154⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1251 u120 120),(R Z6991 u128 128),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u46 Z2333 46),Z3434⟩,⟨⟨Z406,(R Z4718 u120 120),Z406,Z406⟩,⟨(R u91 Z1424 91),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 (R u100 Z2689 100) 116),Z3694⟩,⟨⟨Z688,(R (R Z6041 u16 16) u80 80),Z688,Z688⟩,⟨(R u91 Z1580 91),(R (R Z7545 u104 104) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2941 121),(R Z3996 u8 8)⟩,⟨⟨Z1016,(R (R Z6540 u98 98) u104 104),Z1016,Z1016⟩,(R u37 Z1970 37),(R (R Z3208 u110 110) u128 128),Z4202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1329,Z1329⟩,Z2392,Z3512⟩,⟨⟨Z478,(R Z4843 u8 8),Z478,Z478⟩,⟨(R Z1499 u85 85),(R (R Z7408 u16 16) u80 80),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2753,Z3756⟩,⟨⟨Z761,(R (R Z6175 u16 16) u80 80),Z761,Z761⟩,⟨Z1643,(R (R Z7774 u99 99) u104 104),Z1643,Z1643⟩,(R u121 Z2975 121),(R Z4046 u8 8)⟩,⟨⟨(R u21 Z1100 21),(R (R (R Z6779 u16 16) u68 68) u80 80),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u57 Z2076 57),Z3267,Z4272⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4608 u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1367 27),Z7185,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),Z3578⟩,⟨⟨(R u91 Z544 91),Z5447,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1524,(R (R Z7442 u16 16) u80 80),Z1524,Z1524⟩,(R Z2805 u120 120),Z3816⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1786 u36 36),(R u121 (R u91 Z3041 91) 121),Z4114⟩,⟨⟨Z1138,(R (R Z6883 u68 68) u128 128),Z1138,Z1138⟩,(R Z2222 u99 99),Z3283,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4442,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1228,(R (R (R Z6938 u16 16) u80 80) u104 104),Z1228,Z1228⟩,(R u46 (R u37 Z2281 37) 46),Z3378⟩,⟨⟨Z334,(R Z4678 u120 120),Z334,Z334⟩,⟨Z1394,(R Z7269 u104 104),Z1394,Z1394⟩,Z2613,Z3645⟩,⟨⟨Z647,(R Z5869 u120 120),Z647,Z647⟩,⟨Z1545,(R (R (R Z7487 u16 16) u80 80) u128 128),Z1545,Z1545⟩,(R u57 Z2918 57),Z3868⟩,⟨⟨(R u27 Z941 27),(R (R Z6338 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1901 101),Z3158,Z4164⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6999 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u46 Z2345 46),Z3441⟩,⟨⟨(R u65 Z434 65),Z4726,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1446,(R (R Z7333 u24 24) u98 98),Z1446,Z1446⟩,(R u37 Z2703 37),Z3719⟩,⟨⟨Z702,Z6057,Z702,Z702⟩,⟨(R u91 Z1590 91),(R (R (R Z7659 u24 24) u99 99) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2946,(R Z4008 u8 8)⟩,⟨⟨(R u116 Z1028 116),(R (R Z6572 u99 99) u104 104),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u37 Z1974 37),Z3219,Z4228⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4532,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1347,(R (R (R Z7074 u16 16) u80 80) u104 104),Z1347,Z1347⟩,Z2414,Z3521⟩,⟨⟨Z506,(R Z4888 u8 8),Z506,Z506⟩,⟨Z1503,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u98 98),Z1503,Z1503⟩,Z2768,Z3776⟩,⟨⟨Z766,(R Z6202 u104 104),Z766,Z766⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7809 u104 104),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u121 Z2979 121),Z4058⟩,⟨⟨(R u21 Z1104 21),(R (R (R (R Z6784 u16 16) u68 68) u80 80) u99 99),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2117,Z3271,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4624,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1376 27),(R (R (R Z7192 u16 16) u80 80) u98 98),(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2541,Z3598⟩,⟨⟨Z560,(R Z5734 u120 120),Z560,Z560⟩,⟨Z1528,(R (R (R Z7448 u16 16) u80 80) u98 98),Z1528,Z1528⟩,Z2811,Z3829⟩,⟨⟨Z887,(R (R Z6307 u16 16) u80 80),Z887,Z887⟩,(R u37 Z1879 37),(R (R Z3077 u44 44) u52 52),Z4126⟩,⟨⟨(R Z1146 u85 85),(R (R Z6902 u16 16) u80 80),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u108 Z2255 108),Z3319,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4454 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1233,(R (R (R Z6945 u16 16) u80 80) u128 128),Z1233,Z1233⟩,(R u37 Z2291 37),Z3385⟩,⟨⟨Z350,Z4686,Z350,Z350⟩,⟨(R u27 Z1399 27),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2646 u99 99),Z3663⟩,⟨⟨Z670,(R (R Z5894 u16 16) u80 80),Z670,Z670⟩,⟨Z1551,(R Z7512 u98 98),Z1551,Z1551⟩,(R u57 Z2928 57),Z3891⟩,⟨⟨(R u91 Z973 91),(R (R Z6342 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1941 101),Z3173,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4502,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7035 u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u46 (R Z2353 u38 38) 46),Z3463⟩,⟨⟨(R u65 Z450 65),(R Z4753 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1461 21),(R Z7374 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u37 (R u21 Z2716 21) 37),Z3742⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6103,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1597 91),(R Z7702 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2950 57),(R Z4024 u8 8)⟩,⟨⟨(R u21 Z1046 21),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R (R Z2032 u36 36) u38 38),Z3257,Z4244⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4544,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,Z7084,Z1353,Z1353⟩,Z2430,Z3563⟩,⟨⟨Z510,(R Z5098 u120 120),Z510,Z510⟩,⟨Z1507,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1507,Z1507⟩,(R Z2778 u38 38),Z3786⟩,⟨⟨(R Z772 u80 80),(R (R Z6234 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2998,Z4078⟩,⟨⟨Z1114,(R (R (R Z6791 u16 16) u68 68) u80 80),Z1114,Z1114⟩,(R u46 Z2135 46),Z3275,Z4308⟩⟩,⟨⟨⟨Z287,Z4642,Z287,Z287⟩,⟨(R u91 Z1380 91),(R (R Z7199 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2559,Z3614⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5747 u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1533,(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),Z1533,Z1533⟩,Z2852,Z3837⟩,⟨⟨Z901,(R (R (R Z6311 u16 16) u80 80) u98 98),Z901,Z901⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 Z3111 57),Z4134⟩,⟨⟨(R u21 Z1164 21),(R Z6909 u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 (R u100 Z2260 100) 108),Z3327,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1181,(R Z6924 u104 104),Z1181,Z1181⟩,(R u108 (R u100 Z2266 100) 108),Z3352⟩,⟨⟨Z297,(R Z4660 u120 120),Z297,Z297⟩,⟨(R u91 Z1385 91),Z7212,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 Z2578 116),Z3633⟩,⟨⟨Z621,Z5752,Z621,Z621⟩,⟨Z1538,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1538,Z1538⟩,(R Z2857 u120 120),Z3858⟩,⟨⟨Z924,(R (R (R Z6316 u16 16) u80 80) u99 99),Z924,Z924⟩,(R u101 Z1893 101),(R u121 Z3138 121),Z4144⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1244,(R Z6958 u128 128),Z1244,Z1244⟩,(R u101 Z2322 101),Z3415⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4712 u120 120),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u27 Z1404 27),(R (R Z7302 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 (R u100 Z2683 100) 116),Z3690⟩,⟨⟨Z679,(R (R Z5998 u68 68) u104 104),Z679,Z679⟩,⟨(R u27 Z1564 27),(R Z7528 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2934 121),(R Z3984 u8 8)⟩,⟨⟨(R Z1010 u24 24),Z6359,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u37 Z1961 37),(R (R Z3205 u110 110) u128 128),Z4184⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1319,(R (R Z7053 u16 16) u80 80),Z1319,Z1319⟩,Z2386,Z3508⟩,⟨⟨Z471,(R Z4812 u8 8),Z471,Z471⟩,⟨(R Z1495 u85 85),(R (R (R Z7402 u16 16) u80 80) u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u101 Z2734 101),Z3749⟩,⟨⟨Z724,(R Z6167 u128 128),Z724,Z724⟩,⟨(R Z1629 u16 16),(R (R Z7746 u98 98) u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2972,(R Z4040 u8 8)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6756 u68 68) u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u57 Z2067 57),Z3263,Z4262⟩⟩,⟨⟨⟨Z149,Z4596,Z149,Z149⟩,⟨Z1358,(R Z7176 u24 24),Z1358,Z1358⟩,(R u46 Z2438 46),Z3574⟩,⟨⟨(R u27 Z528 27),Z5436,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1513,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1513,Z1513⟩,(R Z2802 u120 120),Z3810⟩,⟨⟨Z830,(R (R Z6294 u16 16) u80 80),Z830,Z830⟩,(R (R Z1734 u36 36) u38 38),(R u121 (R u91 Z3029 91) 121),(R Z4106 u120 120)⟩,⟨⟨Z1135,(R (R (R Z6855 u68 68) u99 99) u128 128),Z1135,Z1135⟩,(R Z2193 u44 44),Z3280,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4428,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1193,(R (R Z6935 u16 16) u80 80),Z1193,Z1193⟩,(R u108 Z2272 108),Z3373⟩,⟨⟨Z320,Z4668,Z320,Z320⟩,⟨(R u91 Z1390 91),(R (R Z7249 u98 98) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2594,Z3641⟩,⟨⟨(R Z640 u5 5),Z5850,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1542,(R (R Z7480 u16 16) u80 80),Z1542,Z1542⟩,Z2873,Z3862⟩,⟨⟨Z933,(R (R (R Z6320 u16 16) u80 80) u104 104),Z933,Z933⟩,(R u101 Z1897 101),(R u121 Z3149 121),Z4156⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1252 u120 120),(R (R Z6992 u98 98) u99 99),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u46 Z2336 46),Z3436⟩,⟨⟨(R u1 Z411 1),(R Z4720 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1425 91),Z7309,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 (R u100 Z2693 100) 116),Z3696⟩,⟨⟨(R u46 Z689 46),(R (R Z6042 u16 16) u80 80),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1584 91),(R Z7565 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2942 121),(R Z4000 u8 8)⟩,⟨⟨(R u116 Z1019 116),(R Z6564 u98 98),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u37 Z1971 37),(R Z3209 u110 110),Z4210⟩⟩,⟨⟨⟨Z88,Z4526,Z88,Z88⟩,⟨Z1330,(R (R Z7071 u16 16) u80 80),Z1330,Z1330⟩,Z2395,Z3514⟩,⟨⟨Z480,(R Z4852 u8 8),Z480,Z480⟩,⟨Z1500,(R (R Z7409 u16 16) u80 80),Z1500,Z1500⟩,Z2754,Z3757⟩,⟨⟨Z763,(R (R Z6176 u16 16) u80 80),Z763,Z763⟩,⟨(R Z1654 u128 128),(R (R (R Z7775 u99 99) u104 104) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2976 121),(R Z4048 u8 8)⟩,⟨⟨(R u21 Z1101 21),(R (R (R (R Z6781 u16 16) u24 24) u68 68) u80 80),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u57 Z2080 57),Z3268,Z4286⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4610,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1368 27),(R (R Z7188 u16 16) u80 80),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u57 Z2490 57),Z3579⟩,⟨⟨(R u91 Z550 91),(R Z5490 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1525,(R (R (R Z7443 u16 16) u80 80) u128 128),Z1525,Z1525⟩,Z2806,Z3823⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u65 Z859 65),(R u65 Z859 65)⟩,(R Z1787 u36 36),Z3052,Z4116⟩,⟨⟨Z1140,(R (R Z6886 u16 16) u80 80),Z1140,Z1140⟩,(R u108 Z2250 108),Z3284,(R Z4354 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4444,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1229,(R (R Z6941 u16 16) u80 80),Z1229,Z1229⟩,(R u46 (R u37 Z2284 37) 46),Z3380⟩,⟨⟨Z347,(R Z4680 u120 120),Z347,Z347⟩,⟨(R u27 Z1395 27),(R (R Z7271 u104 104) u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2616 u52 52),Z3649⟩,⟨⟨Z666,(R Z5870 u120 120),Z666,Z666⟩,⟨Z1546,(R (R (R Z7488 u16 16) u80 80) u128 128),Z1546,Z1546⟩,(R u57 Z2920 57),Z3875⟩,⟨⟨(R u27 Z945 27),(R (R Z6339 u16 16) u80 80),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1902 101),Z3160,Z4166⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4490,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7011 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u46 Z2348 46),Z3445⟩,⟨⟨(R u65 Z437 65),Z4728,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z7352 u128 128),Z1447,Z1447⟩,(R u37 (R u21 Z2710 21) 37),Z3721⟩,⟨⟨Z703,Z6059,Z703,Z703⟩,⟨(R u91 Z1591 91),(R (R Z7687 u24 24) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2947 57),(R Z4016 u8 8)⟩,⟨⟨(R u116 Z1033 116),(R Z6624 u104 104),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1998 101),Z3236,Z4230⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4538 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1349,(R (R Z7079 u16 16) u80 80),Z1349,Z1349⟩,Z2418,Z3524⟩,⟨⟨Z507,(R (R Z4890 u8 8) u120 120),Z507,Z507⟩,⟨Z1504,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u99 99),Z1504,Z1504⟩,(R Z2774 u38 38),Z3780⟩,⟨⟨Z768,(R Z6203 u104 104),Z768,Z768⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7810 u104 104),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u121 Z2980 121),Z4062⟩,⟨⟨(R u21 Z1105 21),(R (R (R (R Z6785 u16 16) u68 68) u80 80) u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u46 Z2122 46),Z3272,(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4626,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),(R (R (R Z7193 u16 16) u80 80) u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2547,Z3601⟩,⟨⟨Z565,Z5735,Z565,Z565⟩,⟨Z1529,(R (R (R Z7450 u16 16) u80 80) u98 98),Z1529,Z1529⟩,Z2813,Z3830⟩,⟨⟨Z894,(R (R Z6308 u16 16) u80 80),Z894,Z894⟩,(R u37 Z1880 37),(R u116 (R u108 Z3092 108) 116),Z4128⟩,⟨⟨Z1148,Z6903,Z1148,Z1148⟩,(R u108 Z2256 108),Z3321,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4456 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R Z6947 u24 24),Z1235,Z1235⟩,(R u101 Z2313 101),Z3390⟩,⟨⟨Z352,Z4688,Z352,Z352⟩,⟨(R u27 Z1400 27),(R (R Z7296 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2675 116),Z3666⟩,⟨⟨Z671,(R (R Z5895 u16 16) u80 80),Z671,Z671⟩,⟨Z1553,(R Z7513 u99 99),Z1553,Z1553⟩,(R u57 Z2929 57),Z3951⟩,⟨⟨Z985,(R (R Z6343 u16 16) u80 80),Z985,Z985⟩,(R (R (R Z1957 u98 98) u104 104) u110 110),(R u46 Z3174 46),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4504,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7038 u16 16) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u46 (R Z2354 u38 38) 46),Z3465⟩,⟨⟨Z459,(R Z4762 u8 8),Z459,Z459⟩,⟨Z1470,(R Z7396 u128 128),Z1470,Z1470⟩,(R u37 (R u21 Z2719 21) 37),Z3743⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6109 u16 16) u80 80),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1598 91),(R Z7703 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2951 57),(R Z4026 u8 8)⟩,⟨⟨(R u21 Z1049 21),(R (R Z6739 u68 68) u99 99),(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z3258 u128 128),Z4246⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1354,(R Z7094 u128 128),Z1354,Z1354⟩,Z2432,Z3564⟩,⟨⟨Z511,Z5100,Z511,Z511⟩,⟨Z1508,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1508,Z1508⟩,(R Z2779 u38 38),Z3787⟩,⟨⟨(R Z773 u80 80),(R (R Z6235 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 (R u27 Z3003 27) 57),Z4086⟩,⟨⟨Z1115,(R (R (R (R Z6792 u16 16) u68 68) u80 80) u128 128),Z1115,Z1115⟩,(R u108 Z2147 108),Z3276,Z4320⟩⟩,⟨⟨⟨Z293,Z4648,Z293,Z293⟩,⟨(R u91 Z1381 91),(R (R Z7200 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2560,Z3616⟩,⟨⟨(R u108 Z595 108),(R Z5748 u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1534,(R (R (R Z7456 u16 16) u80 80) u99 99),Z1534,Z1534⟩,(R Z2853 u120 120),Z3839⟩,⟨⟨Z904,(R (R (R Z6312 u16 16) u80 80) u98 98),Z904,Z904⟩,(R u101 Z1889 101),(R u57 Z3112 57),Z4136⟩,⟨⟨Z1167,Z6914,Z1167,Z1167⟩,(R u108 Z2261 108),Z3331,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4414,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1182,(R Z6931 u128 128),Z1182,Z1182⟩,(R u108 (R u100 Z2267 100) 108),Z3353⟩,⟨⟨Z298,Z4662,Z298,Z298⟩,⟨(R u91 Z1387 91),(R (R Z7228 u24 24) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2580 116),Z3635⟩,⟨⟨Z630,(R Z5847 u120 120),Z630,Z630⟩,⟨Z1539,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1539,Z1539⟩,Z2861,Z3859⟩,⟨⟨Z930,(R (R (R Z6317 u16 16) u80 80) u104 104),Z930,Z930⟩,(R u101 Z1894 101),(R u121 Z3142 121),Z4146⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4466,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1249 u120 120),(R Z6979 u24 24),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u46 Z2330 46),Z3432⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R Z4714 u120 120),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨(R u91 Z1421 91),(R (R Z7304 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 (R u100 Z2687 100) 116),Z3691⟩,⟨⟨(R u46 Z680 46),(R (R Z6025 u68 68) u128 128),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1565 27),(R Z7529 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2939 121),(R Z3988 u8 8)⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R Z6364 u98 98),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R u37 Z1962 37),(R Z3206 u128 128),Z4186⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4518,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1324,(R Z7067 u128 128),Z1324,Z1324⟩,Z2388,Z3509⟩,⟨⟨Z472,(R Z4831 u8 8),Z472,Z472⟩,⟨Z1496,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1496,Z1496⟩,(R u101 Z2738 101),Z3752⟩,⟨⟨Z739,(R (R Z6173 u16 16) u80 80),Z739,Z739⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z7766 u98 98),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u121 Z2973 121),(R Z4042 u8 8)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6763 u68 68) u128 128),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u57 Z2070 57),Z3265,Z4264⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4598,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1362 27),(R Z7178 u98 98),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2443,Z3575⟩,⟨⟨(R u27 Z531 27),(R Z5439 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1516,(R (R Z7439 u16 16) u80 80),Z1516,Z1516⟩,(R Z2803 u120 120),Z3811⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6295 u16 16) u80 80),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1735 u36 36) u38 38),(R u121 (R u91 Z3038 91) 121),(R Z4108 u120 120)⟩,⟨⟨Z1136,(R (R (R Z6862 u68 68) u104 104) u128 128),Z1136,Z1136⟩,(R u108 Z2197 108),Z3281,Z4344⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4434,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1195 u85 85),(R (R (R Z6936 u16 16) u80 80) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2276,Z3375⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4670,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1391 91),(R Z7254 u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2606,Z3642⟩,⟨⟨(R Z642 u5 5),Z5851,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1543,(R (R (R Z7482 u16 16) u80 80) u128 128),Z1543,Z1543⟩,(R (R Z2881 u24 24) u52 52),Z3863⟩,⟨⟨Z934,(R (R Z6330 u16 16) u80 80),Z934,Z934⟩,(R u101 Z1898 101),(R u121 Z3150 121),Z4158⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4482,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1253 u120 120),(R (R Z6993 u98 98) u104 104),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u46 Z2341 46),Z3437⟩,⟨⟨(R u1 Z417 1),Z4722,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1426 91),(R Z7312 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R u116 Z2695 116) u120 120),Z3716⟩,⟨⟨(R u46 Z690 46),(R (R Z6043 u16 16) u80 80),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1585 91),(R (R Z7634 u24 24) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2943 121),(R Z4004 u8 8)⟩,⟨⟨(R u116 Z1022 116),(R (R Z6570 u99 99) u104 104),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u37 Z1972 37),(R (R Z3210 u110 110) u128 128),Z4222⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1331,(R (R (R Z7072 u16 16) u80 80) u98 98),Z1331,Z1331⟩,Z2401,Z3517⟩,⟨⟨Z497,(R (R Z4885 u8 8) u120 120),Z497,Z497⟩,⟨Z1501,(R (R (R Z7410 u16 16) u80 80) u128 128),Z1501,Z1501⟩,Z2764,Z3763⟩,⟨⟨Z764,Z6189,Z764,Z764⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7789 u99 99),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2977 121),Z4050⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z6782 u16 16) u68 68) u80 80),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u57 Z2083 57),Z3269,Z4290⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4616,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1369 27),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u57 Z2499 57),Z3589⟩,⟨⟨(R u91 Z555 91),Z5492,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1526,(R (R (R (R Z7444 u16 16) u80 80) u98 98) u99 99),Z1526,Z1526⟩,Z2807,Z3826⟩,⟨⟨(R u65 Z866 65),(R (R Z6305 u16 16) u80 80),(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1788 u36 36),(R Z3074 u52 52),Z4118⟩,⟨⟨Z1141,(R Z6891 u98 98),Z1141,Z1141⟩,(R u108 Z2252 108),Z3285,(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1230,(R (R Z6943 u16 16) u80 80),Z1230,Z1230⟩,(R u46 (R u37 Z2285 37) 46),Z3382⟩,⟨⟨Z348,Z4682,Z348,Z348⟩,⟨(R u27 Z1397 27),(R Z7291 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2621 116),Z3651⟩,⟨⟨Z668,(R Z5871 u120 120),Z668,Z668⟩,⟨Z1547,(R (R Z7504 u24 24) u104 104),Z1547,Z1547⟩,(R u57 Z2926 57),Z3880⟩,⟨⟨(R u27 Z954 27),(R (R Z6340 u16 16) u80 80),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1903 101),Z3167,Z4168⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4498 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u46 (R Z2350 u38 38) 46),Z3446⟩,⟨⟨(R u65 Z441 65),Z4730,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1449 21),(R Z7359 u98 98),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u37 Z2712 37),Z3722⟩,⟨⟨Z705,(R Z6064 u98 98),Z705,Z705⟩,⟨(R u91 Z1592 91),(R Z7694 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2948 57),(R Z4020 u8 8)⟩,⟨⟨(R Z1036 u68 68),(R (R (R Z6716 u16 16) u68 68) u80 80),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u101 Z1999 101),Z3251,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4540 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1350,(R (R Z7080 u16 16) u80 80),Z1350,Z1350⟩,Z2427,Z3525⟩,⟨⟨Z508,(R Z4893 u8 8),Z508,Z508⟩,⟨Z1505,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),Z1505,Z1505⟩,(R Z2776 u38 38),Z3783⟩,⟨⟨Z770,(R Z6204 u104 104),Z770,Z770⟩,⟨Z1659,(R (R Z7816 u104 104) u128 128),Z1659,Z1659⟩,(R u121 Z2981 121),Z4070⟩,⟨⟨Z1112,(R (R (R Z6788 u16 16) u68 68) u80 80),Z1112,Z1112⟩,Z2126,Z3273,Z4304⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4634 u120 120),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2548,Z3603⟩,⟨⟨Z567,Z5736,Z567,Z567⟩,⟨Z1530,(R (R (R Z7451 u16 16) u80 80) u98 98),Z1530,Z1530⟩,Z2847,Z3833⟩,⟨⟨Z896,(R (R (R Z6309 u16 16) u80 80) u98 98),Z896,Z896⟩,(R u37 Z1882 37),(R u116 (R u108 Z3098 108) 116),Z4130⟩,⟨⟨(R u21 Z1160 21),Z6906,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u108 (R u100 Z2257 100) 108),Z3322,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1238,Z6948,Z1238,Z1238⟩,(R u101 Z2316 101),Z3401⟩,⟨⟨Z382,Z4690,Z382,Z382⟩,⟨(R u27 Z1401 27),(R (R (R Z7297 u16 16) u80 80) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 (R u100 Z2676 100) 116),Z3668⟩,⟨⟨Z676,(R (R (R Z5969 u16 16) u68 68) u80 80),Z676,Z676⟩,⟨(R u27 Z1554 27),Z7519,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2931 121),(R Z3976 u8 8)⟩,⟨⟨Z989,(R (R (R Z6345 u16 16) u80 80) u128 128),Z989,Z989⟩,Z1958,(R u46 Z3178 46),Z4178⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7044 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u46 (R Z2355 u38 38) 46),Z3489⟩,⟨⟨Z462,(R Z4787 u8 8),Z462,Z462⟩,⟨Z1476,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1476,Z1476⟩,(R u37 (R u21 Z2720 21) 37),Z3745⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z6110 u16 16) u80 80),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1606,(R (R Z7704 u99 99) u128 128),Z1606,Z1606⟩,(R u57 Z2953 57),(R (R Z4034 u8 8) u120 120)⟩,⟨⟨(R u21 Z1055 21),(R (R Z6740 u68 68) u104 104),(R u21 Z1055 21),(R u21 Z1055 21)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z3259 u128 128),Z4248⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4548,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R Z7119 u99 99),Z1355,Z1355⟩,Z2434,Z3566⟩,⟨⟨(R u27 Z515 27),Z5127,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1509,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),Z1509,Z1509⟩,Z2797,Z3789⟩,⟨⟨(R Z774 u80 80),(R (R Z6236 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 (R u27 Z3012 27) 57),Z4088⟩,⟨⟨Z1132,(R Z6795 u68 68),Z1132,Z1132⟩,(R u108 Z2159 108),Z3277,Z4324⟩⟩,⟨⟨⟨Z294,Z4650,Z294,Z294⟩,⟨(R u91 Z1382 91),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2563 u52 52),Z3617⟩,⟨⟨(R u108 Z607 108),(R Z5749 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1535,(R (R (R Z7458 u16 16) u80 80) u99 99),Z1535,Z1535⟩,(R Z2854 u120 120),Z3840⟩,⟨⟨Z906,(R (R (R Z6313 u16 16) u80 80) u99 99),Z906,Z906⟩,(R u101 Z1890 101),(R u121 Z3132 121),Z4138⟩,⟨⟨Z1168,(R Z6916 u128 128),Z1168,Z1168⟩,(R u108 Z2262 108),Z3337,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4416,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1183,(R (R Z6932 u16 16) u80 80),Z1183,Z1183⟩,(R u108 Z2268 108),Z3359⟩,⟨⟨Z300,Z4664,Z300,Z300⟩,⟨(R u91 Z1388 91),(R Z7238 u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2582 116),Z3637⟩,⟨⟨Z637,(R Z5848 u120 120),Z637,Z637⟩,⟨Z1540,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1540,Z1540⟩,Z2862,Z3860⟩,⟨⟨Z931,(R (R (R Z6318 u16 16) u80 80) u104 104),Z931,Z931⟩,(R u101 Z1895 101),(R u121 Z3143 121),Z4148⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4468,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1250 u120 120),(R Z6982 u98 98),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u46 Z2332 46),Z3433⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R Z4716 u120 120),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨(R u91 Z1422 91),(R (R Z7305 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2688 116),Z3692⟩,⟨⟨(R u46 Z681 46),(R (R Z6027 u68 68) u128 128),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1570 27),(R (R Z7531 u99 99) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2940 121),(R Z3992 u8 8)⟩,⟨⟨(R (R Z1014 u24 24) u52 52),(R (R Z6538 u98 98) u104 104),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R u37 Z1969 37),(R (R Z3207 u110 110) u128 128),Z4188⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4520,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,(R (R Z7068 u16 16) u80 80),Z1327,Z1327⟩,Z2389,Z3510⟩,⟨⟨Z475,(R Z4842 u8 8),Z475,Z475⟩,⟨(R Z1498 u85 85),(R (R Z7406 u16 16) u80 80),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u101 Z2740 101),Z3754⟩,⟨⟨(R Z747 u16 16),(R (R Z6174 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1634,(R (R Z7771 u99 99) u104 104),Z1634,Z1634⟩,(R u121 Z2974 121),(R Z4044 u8 8)⟩,⟨⟨Z1095,(R (R (R Z6764 u16 16) u68 68) u80 80),Z1095,Z1095⟩,(R u57 Z2074 57),Z3266,Z4270⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4606 u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1366 27),(R Z7180 u104 104),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u46 Z2449 46),Z3577⟩,⟨⟨(R u91 Z541 91),Z5442,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1518,(R (R Z7441 u16 16) u80 80),Z1518,Z1518⟩,Z2804,Z3813⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1737 u38 38),(R u121 (R u91 Z3040 91) 121),Z4110⟩,⟨⟨Z1137,(R (R Z6877 u68 68) u128 128),Z1137,Z1137⟩,(R u108 Z2203 108),Z3282,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1200 u85 85),(R (R (R Z6937 u16 16) u80 80) u99 99),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u46 (R u37 Z2278 37) 46),Z3376⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4672,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z7257 u99 99) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2610,Z3644⟩,⟨⟨(R Z643 u5 5),Z5852,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1544,(R (R Z7486 u16 16) u80 80),Z1544,Z1544⟩,(R u57 Z2915 57),Z3866⟩,⟨⟨Z935,(R (R Z6337 u16 16) u80 80),Z935,Z935⟩,(R u101 Z1899 101),Z3155,Z4162⟩⟩,⟨⟨⟨Z35,Z4486,Z35,Z35⟩,⟨Z1254,(R Z6998 u98 98),Z1254,Z1254⟩,(R u46 Z2342 46),Z3439⟩,⟨⟨Z429,Z4724,Z429,Z429⟩,⟨(R u91 Z1427 91),(R Z7319 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2700,Z3718⟩,⟨⟨(R u46 Z691 46),(R (R Z6044 u16 16) u80 80),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1586 91),(R (R Z7655 u24 24) u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2945 121),(R Z4006 u8 8)⟩,⟨⟨Z1026,(R (R Z6571 u99 99) u104 104),Z1026,Z1026⟩,(R u37 Z1973 37),Z3211,Z4224⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4530,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,(R (R (R Z7073 u16 16) u80 80) u99 99),Z1344,Z1344⟩,Z2406,Z3519⟩,⟨⟨Z504,(R Z4887 u8 8),Z504,Z504⟩,⟨Z1502,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1502,Z1502⟩,Z2766,Z3775⟩,⟨⟨Z765,Z6191,Z765,Z765⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z7794 u99 99),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z2978 121),Z4052⟩,⟨⟨(R u21 Z1103 21),(R (R (R (R Z6783 u16 16) u68 68) u80 80) u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2112,Z3270,Z4292⟩⟩,⟨⟨⟨Z247,Z4618,Z247,Z247⟩,⟨(R u27 Z1375 27),(R (R Z7191 u16 16) u80 80),(R u27 Z1375 27),(R u27 Z1375 27)⟩,Z2537,Z3591⟩,⟨⟨(R u91 Z557 91),(R Z5689 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1527,(R (R (R (R Z7445 u16 16) u80 80) u98 98) u104 104),Z1527,Z1527⟩,Z2810,Z3828⟩,⟨⟨Z883,(R (R Z6306 u16 16) u80 80),Z883,Z883⟩,(R Z1789 u36 36),(R (R Z3076 u44 44) u52 52),Z4122⟩,⟨⟨(R Z1142 u85 85),(R Z6893 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u108 (R u100 Z2254 100) 108),Z3317,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1232,(R (R Z6944 u16 16) u80 80),Z1232,Z1232⟩,(R u37 Z2290 37),Z3384⟩,⟨⟨Z349,Z4684,Z349,Z349⟩,⟨(R u27 Z1398 27),(R (R Z7293 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2627 116),Z3661⟩,⟨⟨Z669,Z5872,Z669,Z669⟩,⟨Z1549,(R Z7509 u24 24),Z1549,Z1549⟩,(R u57 Z2927 57),Z3881⟩,⟨⟨(R u91 Z967 91),(R (R Z6341 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1904 101),(R u46 Z3172 46),Z4170⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4500 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7015 u104 104) u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u46 (R Z2351 u38 38) 46),Z3447⟩,⟨⟨(R u65 Z443 65),Z4732,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1455 21),(R Z7372 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u37 Z2714 37),Z3724⟩,⟨⟨Z714,(R Z6070 u104 104),Z714,Z714⟩,⟨(R u91 Z1596 91),(R (R Z7696 u98 98) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2949 57),(R Z4022 u8 8)⟩,⟨⟨(R u21 Z1044 21),(R Z6731 u68 68),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z2000 101),Z3252,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4542,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1351,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1351,Z1351⟩,Z2429,Z3539⟩,⟨⟨Z509,Z5076,Z509,Z509⟩,⟨Z1506,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1506,Z1506⟩,(R Z2777 u38 38),Z3784⟩,⟨⟨(R Z771 u80 80),(R (R Z6233 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2982 121),Z4072⟩,⟨⟨Z1113,(R (R (R Z6790 u16 16) u68 68) u80 80),Z1113,Z1113⟩,(R u46 Z2134 46),Z3274,Z4306⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4636 u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1379 91),(R (R Z7197 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2558,Z3613⟩,⟨⟨Z579,Z5737,Z579,Z579⟩,⟨Z1532,(R (R (R (R Z7452 u16 16) u80 80) u98 98) u128 128),Z1532,Z1532⟩,Z2850,Z3835⟩,⟨⟨Z898,(R (R (R Z6310 u16 16) u80 80) u98 98),Z898,Z898⟩,(R u37 Z1883 37),Z3105,Z4132⟩,⟨⟨(R u21 Z1162 21),(R Z6907 u98 98),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u108 (R u100 Z2258 100) 108),Z3326,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1239,(R Z6949 u98 98),Z1239,Z1239⟩,(R u101 Z2317 101),Z3403⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4692,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u27 Z1402 27),(R (R (R Z7298 u16 16) u80 80) u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2677 116),Z3670⟩,⟨⟨Z677,(R (R (R Z5970 u16 16) u68 68) u80 80),Z677,Z677⟩,⟨(R u27 Z1558 27),(R Z7521 u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2932 121),(R Z3978 u8 8)⟩,⟨⟨Z992,(R (R (R Z6346 u16 16) u80 80) u128 128),Z992,Z992⟩,(R u37 Z1959 37),Z3193,Z4180⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7045 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2382,Z3491⟩,⟨⟨Z463,(R Z4801 u8 8),Z463,Z463⟩,⟨Z1483,(R (R Z7400 u16 16) u80 80),Z1483,Z1483⟩,(R u101 Z2729 101),Z3746⟩,⟨⟨(R Z722 u110 110),(R (R Z6111 u16 16) u80 80),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1610,(R Z7731 u128 128),Z1610,Z1610⟩,(R u57 Z2954 57),(R (R Z4036 u8 8) u120 120)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6747 u68 68) u128 128),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R (R Z2035 u8 8) u38 38),(R Z3260 u128 128),Z4252⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R (R Z7129 u98 98) u104 104),Z1356,Z1356⟩,Z2435,Z3568⟩,⟨⟨(R u27 Z518 27),(R Z5134 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1510,(R (R (R Z7434 u16 16) u80 80) u98 98),Z1510,Z1510⟩,(R Z2800 u120 120),Z3791⟩,⟨⟨(R Z775 u80 80),(R Z6291 u128 128),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 (R u27 Z3014 27) 57),Z4096⟩,⟨⟨Z1133,(R (R (R Z6828 u24 24) u68 68) u128 128),Z1133,Z1133⟩,(R (R Z2168 u98 98) u110 110),Z3278,Z4326⟩⟩,⟨⟨⟨Z295,Z4652,Z295,Z295⟩,⟨(R u91 Z1383 91),(R Z7203 u24 24),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u116 Z2568 116),Z3620⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5750,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1536,(R (R (R Z7459 u16 16) u80 80) u99 99),Z1536,Z1536⟩,(R Z2855 u120 120),Z3848⟩,⟨⟨Z908,(R (R (R Z6314 u16 16) u80 80) u99 99),Z908,Z908⟩,(R u101 Z1891 101),(R u121 Z3136 121),Z4140⟩,⟨⟨(R Z1173 u24 24),(R (R Z6917 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u108 (R u100 Z2263 100) 108),Z3341,(R Z4406 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20455 ok20455)
