import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s26542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964250251288) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 120955675271260) (lf 15503515811) (lf 15503515811)) (node (lf 134705007206549) (lf 13154484292) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547829) (lf 8560280149878373056580) (lf 16443547829) (lf 16443547829))) (node (node (lf 1188972293469052934) (lf 109964250529850) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3825639449) (lf 1112510064575086618) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976408625308) (lf 8707601871202370748430) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872510601273245884)) (node (node (lf 5838725143) (lf 1144024266716463128) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 5460875831733246869512) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 8117450179329202356244) (lf 130307497435301) (lf 130307497435301)) (lf 3195163)) (node (node (lf 4228112411) (lf 1035926877187342388) (lf 4228112411) (lf 4228112411)) (node (lf 1925259) (lf 8560280116893024223240) (lf 1925259) (lf 1925259)) (node (lf 61030076833839) (lf 8707908122574102265882) (lf 61030076833839) (lf 61030076833839)) (lf 3293521))) (node (node (node (lf 1597575) (lf 1116999920441557020) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 693632411363393550) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553853078) (lf 1062963870664851536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 8707854103567829532742) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 927828394254614662) (lf 123158725681248) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855787295844221082) (lf 1112519960850972708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 8781541969884674048014) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841345)) (node (node (lf 101165338640532) (lf 954848888547180572) (lf 101165338640532) (lf 101165338640532)) (node (lf 117111747322053) (lf 8117233999950018412552) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643271) (lf 130851816718356) (lf 128108608643271) (lf 128108608643271)) (lf 3162411)) (node (node (lf 999886538786652302) (lf 1035953272043389028) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7449731143) (lf 882783601685987342) (lf 7449731143) (lf 7449731143)) (node (lf 1958097) (lf 108862657576996) (lf 1958097) (lf 1958097)) (lf 3277149))) (node (node (node (lf 10000343173) (lf 126456924258344) (lf 10000343173) (lf 10000343173)) (node (lf 33538930286629) (lf 16577052686) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853147) (lf 1062977064804384872) (lf 14832853147) (lf 14832853147)) (node (lf 17114816747) (lf 9445804936808404729936) (lf 17114816747) (lf 17114816747))) (node (node (lf 14161191059) (lf 1144037463741677664) (lf 14161191059) (lf 14161191059)) (node (lf 35738221977645) (lf 1153057307581481030) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668560) (lf 8781650056275731136526) (lf 140752589668560) (lf 140752589668560)) (lf 17249050873)) (node (node (lf 8043492070650799079562) (lf 810734798640676894) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486466154191170060422) (lf 9445426594857286320136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 8191093043734633545754) (lf 16712016103) (lf 16712016103)) (lf 3473719)) (node (node (lf 1297089473536049176) (lf 12013600776) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 184724396580942) (lf 1062930885316018196) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 7305793462074738245692) (lf 2007251) (lf 2007251)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 13086752814) (lf 2617368583) (lf 2617368583)) (node (lf 1564857) (lf 9933086740) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 9445399576558056931342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768189) (lf 9445732885811436437596) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 117108525670547) (lf 1026904284635398168) (lf 117108525670547) (lf 117108525670547)) (node (lf 138551150198964) (lf 999920075568562268) (lf 138551150198964) (lf 138551150198964)) (node (lf 59930430971941) (lf 6936714443421567451156) (lf 59930430971941) (lf 59930430971941)) (lf 3227913)) (node (node (lf 103914386186389) (lf 1026919677798285356) (lf 103914386186389) (lf 103914386186389)) (node (lf 876611) (lf 8560172030501967134728) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 9445624763136495632410) (lf 16040943843) (lf 16040943843)) (lf 3260741)) (node (node (lf 88255274378863047984037892) (lf 103363488743475) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430134419) (lf 936838891842437156) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 8781641074365243818044) (lf 8121131093) (lf 8121131093)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 1134990677303123992) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 127555362455656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653364884) (lf 1062957273595084868) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040503) (lf 8560289157077627813956) (lf 1040503) (lf 1040503))) (node (node (lf 900803497552822404) (lf 1144021520219095098) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825541145) (lf 1153006175592538138) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 8117414147233648443406) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747966)) (node (node (lf 14429659287) (lf 85764994334748) (lf 14429659287) (lf 14429659287)) (node (lf 11806492703664705601592) (lf 7231763262812585050120) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8707908163813707907236) (lf 8781532965983954173972) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440927)) (node (node (lf 6375596047) (lf 1144024268595511348) (lf 6375596047) (lf 6375596047)) (node (lf 14832738501) (lf 8707863076682223829000) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 7231970443788607258660) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473749))) (node (node (node (lf 1335443) (lf 109964250300446) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 1112479277443743758) (lf 7449600047) (lf 7449600047)) (node (lf 6241869907) (lf 15838838892) (lf 6241869907) (lf 6241869907)) (node (lf 2056315) (lf 8707908146763358076998) (lf 2056315) (lf 2056315))) (node (node (lf 1712271) (lf 138551888470140) (lf 1712271) (lf 1712271)) (node (lf 1126004372998078618) (lf 16577429564) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 122055320911886) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590881)) (node (node (lf 32437673631771) (lf 1116978477548437532) (lf 32437673631771) (lf 32437673631771)) (node (lf 7822338331541218279556) (lf 8781316786604770230280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 9445723839029763080212) (lf 131407143526599) (lf 131407143526599)) (lf 3326251)) (node (node (lf 2080612377) (lf 1144052857240010876) (lf 2080612377) (lf 2080612377)) (node (lf 7449731087) (lf 1044913188271620110) (lf 7449731087) (lf 7449731087)) (node (lf 2105581) (lf 122056797306916) (lf 2105581) (lf 2105581)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 13086605356) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 999877190588547086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569883) (lf 1153051256375214188) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 130856648556636) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 1144039662764933220) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 1062963873282097232) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772459235) (lf 8781713106670514438158) (lf 15772459235) (lf 15772459235)) (lf 1157564759124410592)) (node (node (lf 1286173) (lf 125351036813352) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 8117306057544056471560) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 103364428267546) (lf 16712016073) (lf 16712016073)) (lf 3391803)) (node (node (lf 319523) (lf 990866692798906376) (lf 319523) (lf 319523)) (node (lf 15101206735) (lf 882790198755754010) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 8707746011679214305340) (lf 2023635) (lf 2023635)) (lf 3342701))) (node (node (node (lf 10134610055) (lf 136352529055790) (lf 10134610055) (lf 10134610055)) (node (lf 1564851) (lf 1062947928283119636) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 84671925010446) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 8781713149551467921500) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99516071190661) (lf 109961363685400) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362592315) (lf 666609719791747080) (lf 4362592315) (lf 4362592315)) (node (lf 64328208785445) (lf 8191093040436098662420) (lf 64328208785445) (lf 64328208785445)) (lf 3211535)) (node (node (lf 121508719730843) (lf 13422297132) (lf 121508719730843) (lf 121508719730843)) (node (lf 1679555) (lf 7674737322161552801800) (lf 1679555) (lf 1679555)) (node (lf 59930565189677) (lf 122056126218266) (lf 59930565189677) (lf 59930565189677)) (lf 3227975)) (node (node (lf 125906229436549) (lf 135802840514628) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734814781461) (lf 1044925282899525668) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 8781541999571487998020) (lf 8389566517) (lf 8389566517)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 878304192388087836) (lf 548899) (lf 548899)) (node (lf 1342104577880981538) (lf 129751768293484) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1761367) (lf 999907978323411014) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 8781695121958818873412) (lf 2089207) (lf 2089207))) (node (node (lf 10537246853) (lf 123158389325888) (lf 10537246853) (lf 10537246853)) (node (lf 16711622837) (lf 1112496871106445348) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 7305793436785970806798) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140203773386943)) (node (node (lf 1253401) (lf 1116978477548273692) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 8559928836122088685576) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8781541973183208931348) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 87421577519247) (lf 123158724870208) (lf 87421577519247) (lf 87421577519247)) (node (lf 14832738445) (lf 8781695088973470040072) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983758) (lf 8707709969688055742500) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3408215))) (node (node (node (lf 1089541) (lf 13086588968) (lf 1089541) (lf 1089541)) (node (lf 483379) (lf 882803942785318926) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 1044956069225103452) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 127557308317776) (lf 8389615675) (lf 8389615675))) (node (node (lf 114358739894408) (lf 1117009268907638868) (lf 114358739894408) (lf 114358739894408)) (node (lf 35738222026781) (lf 1112497972765573188) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838175) (lf 140747018862606) (lf 8657838175) (lf 8657838175)) (lf 14167680482238421467232)) (node (node (lf 10404368998033204142098) (lf 1144024266984898588) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1630279) (lf 7231817306008113594376) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8781695095570539806740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391797)) (node (node (lf 6509813785) (lf 806225706286743560) (lf 6509813785) (lf 6509813785)) (node (lf 14966972615) (lf 738671712144752660) (lf 14966972615) (lf 14966972615)) (node (lf 2105553) (lf 140748495257636) (lf 2105553) (lf 2105553)) (lf 3457381))) (node (node (node (lf 13221798021) (lf 13423370284) (lf 13221798021) (lf 13221798021)) (node (lf 103915996881045) (lf 1071955127135223822) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718605909) (lf 7231790287708884205582) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019261) (lf 130856782774366) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 46732801155093) (lf 1135043458626453624) (lf 46732801155093) (lf 46732801155093)) (node (lf 95507501207548606221221916) (lf 16577691740) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772442787) (lf 7231817312605183361044) (lf 15772442787) (lf 15772442787)) (lf 3227907)) (node (node (lf 33537051025429) (lf 123158724870184) (lf 33537051025429) (lf 33537051025429)) (node (lf 1044949476249747652) (lf 103363220307976) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8255283307) (lf 8781496940485470027802) (lf 8255283307) (lf 8255283307)) (lf 3350935)) (node (node (lf 1017911383462019235) (lf 1071931485487259656) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1843409) (lf 990876589812842522) (lf 1843409) (lf 1843409)) (node (lf 2056371) (lf 114361826410556) (lf 2056371) (lf 2056371)) (lf 3359091))) (node (node (node (lf 13356032135) (lf 109964250480692) (lf 13356032135) (lf 13356032135)) (node (lf 1564823) (lf 1153057304226037780) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 8707556835206096961550) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664527037) (lf 8781713150650979549278) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7822122132367603810436) (lf 6862999526919656341528) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228341807) (lf 882782501905924104) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 7231970434992514236436) (lf 128108474425509) (lf 128108474425509)) (lf 3391763)) (node (node (lf 121508719730829) (lf 136352864600108) (lf 121508719730829) (lf 121508719730829)) (node (lf 1695939) (lf 8707800026287440527368) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517228) (lf 8191345245313766752282) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3244363)) (node (node (lf 1026919682161262724) (lf 114358605185075) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 64327135043605) (lf 882808890453426236) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 8707800059272789360708) (lf 16980582645) (lf 16980582645)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 954870333855924252) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370914) (lf 140754065391744) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 122609976533143) (lf 1153030365654286406) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445950943288) (lf 8191291226307494019142) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1216014783430647814) (lf 138551552344128) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4094124059) (lf 990890335318802468) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862815) (lf 8707745986390446866446) (lf 140202833862815) (lf 140202833862815)) (lf 9445881518900173848766)) (node (node (lf 3825410057) (lf 8264952078723155656732) (lf 3825410057) (lf 3825410057)) (node (lf 1459221260487139394) (lf 5682263782215928414216) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 61029808365639) (lf 120956211920916) (lf 61029808365639) (lf 61029808365639)) (lf 3326245)) (node (node (lf 122608365592731) (lf 1144030867007455316) (lf 122608365592731) (lf 122608365592731)) (node (lf 6376005711) (lf 666610819571810318) (lf 6376005711) (lf 6376005711)) (node (lf 16040927441) (lf 8117450188125295378468) (lf 16040927441) (lf 16040927441)) (lf 3539287))) (node (node (node (lf 2483200005) (lf 116561319460904) (lf 2483200005) (lf 2483200005)) (node (lf 1532083) (lf 936847138313863182) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 1044957168736731230) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114833147) (lf 8781650092559614853200) (lf 17114833147) (lf 17114833147))) (node (node (lf 1812127763) (lf 1026943873429831776) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860085) (lf 1112516664463523908) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838161) (lf 8781641049076476379150) (lf 8657838161) (lf 8657838161)) (lf 17249067261)) (node (node (lf 102815008792731) (lf 9150593952646429409308) (lf 102815008792731) (lf 102815008792731)) (node (lf 127008023060679) (lf 8191047997842755108872) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 7231862351899992031258) (lf 66527500754985) (lf 66527500754985)) (lf 3522869)) (node (node (lf 6510092313) (lf 846775145363636232) (lf 6510092313) (lf 6510092313)) (node (lf 14966972559) (lf 9933258772) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 9445723847825856102436) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506535))) (node (node (node (lf 1543577607) (lf 136352529055788) (lf 1543577607) (lf 1543577607)) (node (lf 9002839869819446395028) (lf 846775146168942612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057693) (lf 8191020979543525720078) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 130857722298476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840616371656237074) (lf 6641530511643681980440) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 139100906021045) (lf 16577790056) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520101) (lf 8559982885914686996500) (lf 59930162520101) (lf 59930162520101)) (lf 3547567)) (node (node (lf 6241361941) (lf 837768490630152236) (lf 6241361941) (lf 6241361941)) (node (lf 1044949476249731208) (lf 8781496930589865377800) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1007723) (lf 8707745992987516633114) (lf 1007723) (lf 1007723)) (lf 3547567)) (node (node (lf 55528357437477) (lf 84671790997530) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839151123) (lf 1071941383105658906) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 127555966140476) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3539315))) (node (node (node (lf 9740061028098481635332) (lf 1116999922052169780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361316282518) (lf 10335182874) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265136760400524181660) (lf 7231862345302922264590) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345131196)) (node (node (lf 7822230220957885309060) (lf 7896044216647034552344) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341871) (lf 999876092217769992) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 8707709960891962720276) (lf 130307766132901) (lf 130307766132901)) (lf 3293461)) (node (node (lf 990895282651824268) (lf 139651399532590) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1794243) (lf 127552476479496) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 9445723842328297963546) (lf 139104127639781) (lf 139104127639781)) (lf 3178833)) (node (node (lf 3154452519) (lf 1466508) (lf 3154452519) (lf 3154452519)) (node (lf 121510330785941) (lf 999902480765272124) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549861) (lf 129755526299716) (lf 16980549861) (lf 16980549861)) (lf 3309953))))) (node (node (node (node (node (lf 155653) (lf 954870333587488792) (lf 155653) (lf 155653)) (node (lf 126455045701766) (lf 122055186694195) (lf 126455045701766) (lf 126455045701766)) (node (lf 134704470204565) (lf 990899679557025860) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 8707854102468317904964) (lf 16443416757) (lf 16443416757))) (node (node (lf 1188972293469052932) (lf 1008913531397734458) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8120639541) (lf 999897533902471194) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 8781388847497343172622) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 10268893331) (lf 6862900449926877265948) (lf 10268893331) (lf 10268893331)) (node (lf 4362592317) (lf 5682236760618164142088) (lf 4362592317) (lf 4362592317)) (node (lf 134705543946405) (lf 8191237155624174780436) (lf 134705543946405) (lf 134705543946405)) (lf 3277083)) (node (node (lf 6375596059) (lf 1116991671687970868) (lf 6375596059) (lf 6375596059)) (node (lf 8634058124478226382986) (lf 8707854069482969071624) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438324271) (lf 8781695098869074690074) (lf 69826438324271) (lf 69826438324271)) (lf 3342673))) (node (node (node (lf 1204363) (lf 1135014318951071772) (lf 1204363) (lf 1204363)) (node (lf 1351139265865949220) (lf 806229005224329230) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 9076798001593970114710) (lf 14765097052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 9445723866517553774662) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9597722761) (lf 125357748936804) (lf 9597722761) (lf 9597722761)) (node (lf 1126004373065261234) (lf 12616958003) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 9445624756539425865742) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808609)) (node (node (lf 101165338640520) (lf 1008892084880932892) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907840344261) (lf 8191020976244990836744) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 8560280123490093989908) (lf 131407277777095) (lf 131407277777095)) (lf 3195179)) (node (node (lf 999903581552459926) (lf 1117018065336205412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302181903) (lf 9530605582) (lf 5302181903) (lf 5302181903)) (node (lf 17248919785) (lf 114360215797796) (lf 17248919785) (lf 17248919785)) (lf 3293533))) (node (node (node (lf 11074084997) (lf 136352529055784) (lf 11074084997) (lf 11074084997)) (node (lf 33538930286613) (lf 990890333842407438) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967070931) (lf 1071984264059142248) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 122060555403356) (lf 17114816731) (lf 17114816731))) (node (node (lf 10403111059) (lf 1035953271707844708) (lf 10403111059) (lf 10403111059)) (node (lf 35738221977629) (lf 13960110160) (lf 35738221977629) (lf 35738221977629)) (node (lf 140752589652176) (lf 8707908115977032499214) (lf 140752589652176) (lf 140752589652176)) (lf 141304224751841)) (node (node (lf 8043618172539944263818) (lf 1116979577060065310) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8486466157489704943750) (lf 6936714436824497684488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 8707601877799440515098) (lf 15638257865) (lf 15638257865)) (lf 3506487)) (node (node (lf 1297089473536032792) (lf 16577003528) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 22549241934) (lf 1153002877863591956) (lf 22549241934) (lf 22549241934)) (node (lf 2007219) (lf 107764756545596) (lf 2007219) (lf 2007219)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 13423370286) (lf 4764852231) (lf 4764852231)) (node (lf 1515687) (lf 990873288056397844) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 6051225688587089690638) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 8707908158857985982556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117110136283283) (lf 1116976278524985368) (lf 117110136283283) (lf 117110136283283)) (node (lf 1135011022429913244) (lf 1153057309057876060) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 57731139018789) (lf 7231862348601457147924) (lf 57731139018789) (lf 57731139018789)) (lf 3260681)) (node (node (lf 121506572230805) (lf 1116991671687872556) (lf 121506572230805) (lf 121506572230805)) (node (lf 876635) (lf 8707745983091911983112) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 114359544709146) (lf 16846282987) (lf 16846282987)) (lf 3293509)) (node (node (lf 88255274414891845003001860) (lf 103363489226812) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8043744303020015894674) (lf 11007000612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 108864805060676) (lf 8121131061) (lf 8121131061)) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 878288799225069596) (lf 548871) (lf 548871)) (node (lf 57728185999369) (lf 127552745037928) (lf 57728185999369) (lf 57728185999369)) (node (lf 1098995421161226388) (lf 1071964472849842244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974951) (lf 8707863109667572662340) (lf 974951) (lf 974951))) (node (node (lf 1155211) (lf 13423370304) (lf 1155211) (lf 1155211)) (node (lf 8120639529) (lf 1153006175593095194) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 8560136005003482988558) (lf 69825364451415) (lf 69825364451415)) (lf 115457138711704186634616894)) (node (node (lf 10671546515) (lf 810733698323677212) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 78074452492296) (lf 565315) (lf 565315)) (node (lf 9003056068993060733092) (lf 9445615752638705991700) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178785)) (node (node (lf 6375858207) (lf 1008908577555349562) (lf 6375858207) (lf 6375858207)) (node (lf 15906480325) (lf 8781650052977196253192) (lf 15906480325) (lf 15906480325)) (node (lf 16040943847) (lf 103365099356196) (lf 16040943847) (lf 16040943847)) (lf 3490133))) (node (node (node (lf 1597587) (lf 1026927928028200990) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 846775145766289422) (lf 7449468943) (lf 7449468943)) (node (lf 8255152219) (lf 15973056622) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 8781713137456840015942) (lf 8523849851) (lf 8523849851))) (node (node (lf 1155209) (lf 139651400097918) (lf 1155209) (lf 1155209)) (node (lf 1548349) (lf 990895284127760444) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 127552879132686) (lf 6510338141) (lf 6510338141)) (lf 70926889590849)) (node (node (lf 50031738740763) (lf 1144000075715313692) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 9445399573259522048008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 8707863083279293595668) (lf 131407143297191) (lf 131407143297191)) (lf 3457325)) (node (node (lf 4362330141) (lf 98415687041032) (lf 4362330141) (lf 4362330141)) (node (lf 14027448519) (lf 1062927586781134862) (lf 14027448519) (lf 14027448519)) (node (lf 1941713) (lf 127554355527716) (lf 1941713) (lf 1941713)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 107214463729708) (lf 13221601413) (lf 13221601413)) (node (lf 93091568007182266614972436) (lf 1044913186862333966) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846119067) (lf 5682263785514463297550) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 140752253354076) (lf 2072701) (lf 2072701))) (node (node (lf 46732801122323) (lf 1117019164512288870) (lf 46732801122323) (lf 46732801122323)) (node (lf 68723839311901) (lf 14764703795) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 9445795893325266255886) (lf 15369789603) (lf 15369789603)) (lf 3162371)) (node (node (lf 1946378261) (lf 126450682658856) (lf 1946378261) (lf 1946378261)) (node (lf 128106595147913) (lf 8191093033839028895752) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 8117414153830718210074) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440955)) (node (node (lf 811043) (lf 999897532694511624) (lf 811043) (lf 811043)) (node (lf 15101206729) (lf 891797398010511386) (lf 15101206729) (lf 15101206729)) (node (lf 2023603) (lf 8781532987974186729532) (lf 2023603) (lf 2023603)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 138551552344110) (lf 11208351879) (lf 11208351879)) (node (lf 1466535) (lf 1112518860265586708) (lf 1466535) (lf 1466535)) (node (lf 123709890928845) (lf 8117261024846317568014) (lf 123709890928845) (lf 123709890928845)) (node (lf 141304224719037) (lf 9445795936206219739228) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 117110136316053) (lf 1008889885857513496) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592303) (lf 693631317556019208) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280612) (lf 8707601874500905631764) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244303)) (node (node (lf 103914386137229) (lf 139646432968748) (lf 103914386137229) (lf 103914386137229)) (node (lf 1794253) (lf 108860778528776) (lf 1794253) (lf 1794253)) (node (lf 68726792429613) (lf 127553684439066) (lf 68726792429613) (lf 68726792429613)) (lf 3293511)) (node (node (lf 98967120789636) (lf 108861046964275) (lf 98967120789636) (lf 98967120789636)) (node (lf 64327672045637) (lf 1062939681409040420) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564565) (lf 9445624786226239815748) (lf 7852564565) (lf 7852564565)) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 107212853215260) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966160048162) (lf 135805524869228) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 52232641372183) (lf 1044943974597197894) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 8781713136357328388164) (lf 2023655) (lf 2023655))) (node (node (lf 918820095354028164) (lf 125357412614208) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16711622809) (lf 1112497970618089508) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 107761669537806) (lf 140202833862871) (lf 140202833862871)) (lf 9445881521099734106334)) (node (node (lf 1677910025) (lf 1134992876326191132) (lf 1677910025) (lf 1677910025)) (node (lf 1728707) (lf 8707502788712033533960) (lf 1728707) (lf 1728707)) (node (lf 57731273482311) (lf 9445624759837960749076) (lf 57731273482311) (lf 57731273482311)) (lf 3326241)) (node (node (lf 122606218076311) (lf 125357748158528) (lf 122606218076311) (lf 122606218076311)) (node (lf 15906480269) (lf 9445777875628221857800) (lf 15906480269) (lf 15906480269)) (node (lf 16040960233) (lf 7305793448880598712356) (lf 16040960233) (lf 16040960233)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 107214463729704) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 882783600276701198) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 1062970467734618204) (lf 6376087579) (lf 6376087579)) (node (lf 8523833435) (lf 129756331606096) (lf 8523833435) (lf 8523833435))) (node (node (lf 1204243) (lf 1026938375871692886) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 936856486645727300) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313297) (lf 8191345238716696985614) (lf 70925010313297) (lf 70925010313297)) (lf 14167680482238421270592)) (node (node (lf 10404369013426501156891) (lf 8265096193911231774748) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12027736550504854511682) (lf 7674539163777948139528) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 8781713109969049321492) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 6510092319) (lf 806229004821676040) (lf 6510092319) (lf 6510092319)) (node (lf 16040714439) (lf 846758103201841172) (lf 16040714439) (lf 16040714439)) (node (lf 1153052362330144976) (lf 8191345250811324891172) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3359079))) (node (node (node (lf 7231862348606289805445) (lf 123158389325868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702859460773) (lf 806229005626982420) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133398294557) (lf 7305577264003856629774) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492573) (lf 140752387571806) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801187861) (lf 1144050657881211000) (lf 46732801187861) (lf 46732801187861)) (node (lf 95509714830349899919622172) (lf 15570108467) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 84672327663636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163)) (node (node (lf 51129237069845) (lf 125357748158504) (lf 51129237069845) (lf 51129237069845)) (node (lf 936859236700815496) (lf 8117414143935113560072) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 893035) (lf 107762474844186) (lf 893035) (lf 893035)) (lf 3375425)) (node (node (lf 1351717) (lf 1071931486091722760) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 999883789067599898) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8707800054874742849596) (lf 1859795) (lf 1859795)) (lf 3391859))) (node (node (node (lf 7305658333200028598407) (lf 954870335466537012) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2023615) (lf 1112479278249050138) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 8781343811501069385742) (lf 139103322218653) (lf 139103322218653)) (lf 139104664395965)) (node (node (lf 7822230220957885309074) (lf 810731500105793560) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341791) (lf 891789701160681480) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 103364025614356) (lf 130307497681093) (lf 130307497681093)) (lf 3522835)) (node (node (lf 846763051944411276) (lf 139651399532588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1794255) (lf 9445669789237164769288) (lf 1794255) (lf 1794255)) (node (lf 13429788191944845590572) (lf 8560280126788628873242) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 1026919682161262724) (lf 114361222922320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12544308438262509879364) (lf 891816089708183612) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 120959433146436) (lf 16712114405) (lf 16712114405)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 963877533110681628) (lf 1597573) (lf 1597573)) (node (lf 4094009381) (lf 666610813599121422) (lf 4094009381) (lf 4094009381)) (node (lf 1108007568553951430) (lf 13959790672) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515448) (lf 8781587036667273412678) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1216014783430770703) (lf 139651063988288) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 94905178124558541550665754) (lf 1112518861339328548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 8781532962685419290638) (lf 140202699579551) (lf 140202699579551)) (lf 2105473)) (node (node (lf 10330428896601853558792) (lf 9150395794262824747036) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1459212463387459588) (lf 6051198663690790535176) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61029808136231) (lf 122055723565076) (lf 61029808136231) (lf 61029808136231)) (lf 3375401)) (node (node (lf 122606218043535) (lf 1026943873765376096) (lf 122606218043535) (lf 122606218043535)) (node (lf 7449747535) (lf 693632417336082446) (lf 7449747535) (lf 7449747535)) (node (lf 1958121) (lf 8191237164420267802660) (lf 1958121) (lf 1958121)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 117660831105064) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 9529876494) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 1062971567246245982) (lf 14967087323) (lf 14967087323)) (node (lf 16980599019) (lf 8707908152260916215888) (lf 16980599019) (lf 16980599019))) (node (node (lf 82814444134824463330082835) (lf 1035951072684589152) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064438813) (lf 1112519962998456388) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212113) (lf 9445723835731228196878) (lf 123710025212113) (lf 123710025212113)) (lf 141304359002337)) (node (node (lf 102814874558611) (lf 9150611967044938924060) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486466157489772093634) (lf 8559982879317617229832) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738601) (lf 7674584209669826576410) (lf 66527500738601) (lf 66527500738601)) (lf 3359031)) (node (node (lf 1297071879068287000) (lf 882803942382665736) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 16040714383) (lf 990873291277959188) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 8707863092075386617892) (lf 2023669) (lf 2023669)) (lf 3539303))) (node (node (node (lf 2617319431) (lf 138551552344108) (lf 2617319431) (lf 2617319431)) (node (lf 9002857884217955877012) (lf 882803943187972116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718556701) (lf 8559955861018387841038) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 140753327095916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83418980840616371454885892) (lf 702645109048705048) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100906021021) (lf 16577822828) (lf 139100906021021) (lf 139100906021021)) (node (lf 55531981545509) (lf 8707556838504631844884) (lf 55531981545509) (lf 55531981545509)) (lf 3383707)) (node (node (lf 6241624093) (lf 98960341893164) (lf 6241624093) (lf 6241624093)) (node (lf 745551) (lf 107761266884616) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 8781532969282489057306) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 55528894308389) (lf 135800021942298) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430150867) (lf 846766899294863396) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 129754989428796) (lf 2007157) (lf 2007157)) (lf 3252619))) (node (node (node (lf 1188963496369373188) (lf 1135014320561684532) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515577) (lf 12013748250) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 90169483231246) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345000124)) (node (node (lf 1237015) (lf 954846689523925016) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 1044912088491556872) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644037) (lf 8781496937186935144468) (lf 134705812644037) (lf 134705812644037)) (lf 3326229)) (node (node (lf 1302559) (lf 837768491032854580) (lf 1302559) (lf 1302559)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 16980484325) (lf 8560289133987883630618) (lf 16980484325) (lf 16980484325)) (lf 3211601)) (node (node (lf 6912548903) (lf 1146999) (lf 6912548903) (lf 6912548903)) (node (lf 117112149942421) (lf 1044938477039059004) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 130855037943876) (lf 16980549845) (lf 16980549845)) (lf 878287699444989976))))) (node (node (node (node (node (lf 286725) (lf 1026927927625547800) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 135804585345118) (lf 22542605918217) (lf 22542605918217)) (node (lf 1098999269653364932) (lf 999906878811783236) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040562678857908) (lf 8781641078763290329156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268778629) (lf 1116999922454822970) (lf 10268778629) (lf 10268778629)) (node (lf 4362543145) (lf 1112518860668239898) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 7231970431693979353102) (lf 69825498701911) (lf 69825498701911)) (lf 70927023726687)) (node (node (lf 10671562903) (lf 109961632088092) (lf 10671562903) (lf 10671562903)) (node (lf 4362575929) (lf 6051171642093026263048) (lf 4362575929) (lf 4362575929)) (node (lf 9003074085041039229124) (lf 8560172037099036901396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293467)) (node (node (lf 2080563215) (lf 1144013269854847028) (lf 2080563215) (lf 2080563215)) (node (lf 14027432133) (lf 8781641045777941495816) (lf 14027432133) (lf 14027432133)) (node (lf 69826438291503) (lf 8781713113267584204826) (lf 69826438291503) (lf 69826438291503)) (lf 3375445))) (node (node (node (lf 1335435) (lf 1144021518205829148) (lf 1335435) (lf 1335435)) (node (lf 3154436111) (lf 693632415926796302) (lf 3154436111) (lf 3154436111)) (node (lf 1794139) (lf 14899314782) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 8781650087062056714310) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171597) (lf 126457260564582) (lf 1171597) (lf 1171597)) (node (lf 9224227824150620029082) (lf 12617932860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 114358739402766) (lf 1843297) (lf 1843297)) (lf 70927023808577)) (node (node (lf 101165338624136) (lf 1026906483658850332) (lf 101165338624136) (lf 101165338624136)) (node (lf 125908377215173) (lf 8559955857719852957704) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 8707854076080038838292) (lf 131407277777063) (lf 131407277777063)) (lf 3244331)) (node (node (lf 999903581552459918) (lf 1117019164847833190) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7449862223) (lf 990869992743075854) (lf 7449862223) (lf 7449862223)) (node (lf 1941737) (lf 8707800041680603316260) (lf 1941737) (lf 1941737)) (lf 3342685))) (node (node (node (lf 13221568645) (lf 138551552344104) (lf 13221568645) (lf 13221568645)) (node (lf 33538661720085) (lf 1112510063769780238) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846151899) (lf 1153049057351958632) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 127558113624156) (lf 17114816699) (lf 17114816699))) (node (node (lf 14161240211) (lf 1117018065000661092) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 16577593424) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 8781695092272004923406) (lf 6913040483) (lf 6913040483)) (lf 17249050849)) (node (node (lf 8043618171440365453450) (lf 1144024267119116318) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114912455614661) (lf 7231862342004387381256) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016101) (lf 8781388854094412939290) (lf 16712016101) (lf 16712016101)) (lf 3522871)) (node (node (lf 1335331) (lf 990866690986631176) (lf 1335331) (lf 1335331)) (node (lf 184724396580942) (lf 738675010679635994) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 8117450201319434911804) (lf 2056439) (lf 2056439)) (lf 3260781))) (node (node (node (lf 4764917767) (lf 123158389325870) (lf 4764917767) (lf 4764917767)) (node (lf 1515671) (lf 990890334245060628) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 6936669404126758780942) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180221) (lf 8781695135152958406748) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99516339658901) (lf 810731499300421656) (lf 99516339658901) (lf 99516339658901)) (node (lf 1135011022429913244) (lf 1062971569863491678) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 64328745918533) (lf 90169885884436) (lf 64328745918533) (lf 64328745918533)) (lf 3326217)) (node (node (lf 103914386186381) (lf 102258876825644) (lf 103914386186381) (lf 103914386186381)) (node (lf 1486246157188972610) (lf 8781532959386884407304) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1126030764565946594) (lf 8707800036183045177370) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342661)) (node (node (lf 88255274414894044026257412) (lf 135802303643708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1744981) (lf 990882087370981412) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8117459212916736180292) (lf 8389566565) (lf 8389566565)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 107212853018652) (lf 286739) (lf 286739)) (node (lf 10920940896786378440740) (lf 129751768203315) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 9003002017000365523092) (lf 13288702022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974935) (lf 8781650085962545086532) (lf 974935) (lf 974935))) (node (node (lf 1171595) (lf 116561319460928) (lf 1171595) (lf 1171595)) (node (lf 8120639513) (lf 1112492473059868708) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 8707709957593427836942) (lf 69825364451359) (lf 69825364451359)) (lf 141304358887647)) (node (node (lf 14429642899) (lf 837755296490553372) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 8117206978352254140424) (lf 581699) (lf 581699)) (node (lf 9003074083391570215076) (lf 108861583835156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553)) (node (node (lf 52228882915343) (lf 1116994970222854202) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758931085) (lf 9445732839631948070920) (lf 13758931085) (lf 13758931085)) (node (lf 17114718439) (lf 8117414159328276348964) (lf 17114718439) (lf 17114718439)) (lf 3539285))) (node (node (node (lf 1597603) (lf 1116999920575774750) (lf 1597603) (lf 1597603)) (node (lf 11142328850567594819598) (lf 1112492471583473678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241869851) (lf 17181016192) (lf 6241869851) (lf 6241869851)) (node (lf 8389615723) (lf 120960238452816) (lf 8389615723) (lf 8389615723))) (node (node (lf 1712269) (lf 1008922877850550356) (lf 1712269) (lf 1712269)) (node (lf 35738222026805) (lf 999902483382517820) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 129751902421006) (lf 70925010329681) (lf 70925010329681)) (lf 70926889394241)) (node (node (lf 50031738707987) (lf 1008916278163537948) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670170696942895236) (lf 6051225685288554807304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 8781650059574266019860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440943)) (node (node (lf 6509813789) (lf 135799082385416) (lf 6509813789) (lf 6509813789)) (node (lf 14966989007) (lf 1071934786035892238) (lf 14966989007) (lf 14966989007)) (node (lf 2105577) (lf 129753378816036) (lf 2105577) (lf 2105577)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 107214866432044) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447589) (lf 1062927584633184270) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 6051198666989325418510) (lf 1810525) (lf 1810525)) (node (lf 70926889607277) (lf 127558247841886) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 29139004497941) (lf 1135033563021803622) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661785629) (lf 14765416540) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772475619) (lf 6051225691885624573972) (lf 15772475619) (lf 15772475619)) (lf 3195139)) (node (node (lf 4093878299) (lf 139646432804904) (lf 4093878299) (lf 4093878299)) (node (lf 128107132035269) (lf 8781388844198808289288) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 8560136011600552755226) (lf 1925227) (lf 1925227)) (lf 3178813)) (node (node (lf 11208532131) (lf 1062947927477813256) (lf 11208532131) (lf 11208532131)) (node (lf 15101206729) (lf 936833394284298266) (lf 15101206729) (lf 15101206729)) (node (lf 2056419) (lf 9445615774628938547260) (lf 2056419) (lf 2056419)) (lf 3309935))) (node (node (node (lf 13355835527) (lf 878304193998700596) (lf 13355835527) (lf 13355835527)) (node (lf 1466519) (lf 1153002877057654804) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 8191048001141289992206) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 8707908159957497610334) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117110136348821) (lf 1134990677302935576) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592287) (lf 738667313829806088) (lf 4362592287) (lf 4362592287)) (node (lf 107598678058756990325784612) (lf 8781388850795878055956) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260687)) (node (node (lf 121506572181645) (lf 123158724870188) (lf 121506572181645) (lf 121506572181645)) (node (lf 1925325) (lf 9445624753240890982408) (lf 1925325) (lf 1925325)) (node (lf 1639378441399517284) (lf 129752707727386) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443)) (node (node (lf 125356406513826) (lf 108861047365702) (lf 125356406513826) (lf 125356406513826)) (node (lf 51132995510293) (lf 1071946880663797796) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 114362363281476) (lf 7852564533) (lf 7852564533)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 109961632899100) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 130851279847475) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12618104422856248672278) (lf 1062958373106712646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 9445795923012080205892) (lf 2023639) (lf 2023639))) (node (node (lf 1171471) (lf 126456924258368) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 936847139790258212) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 8117450176030667472910) (lf 123710025162911) (lf 123710025162911)) (lf 9445881521099734106302)) (node (node (lf 1677893641) (lf 6862999529118679597084) (lf 1677893641) (lf 1677893641)) (node (lf 1859779) (lf 8781289765007005958152) (lf 1859779) (lf 1859779)) (node (lf 57731273482279) (lf 114359142055956) (lf 57731273482279) (lf 57731273482279)) (lf 3195173)) (node (node (lf 105014032031887) (lf 136352864600128) (lf 105014032031887) (lf 105014032031887)) (node (lf 8707854109071898083468) (lf 8781713103371979554824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936173) (lf 7674728330355460833316) (lf 17248936173) (lf 17248936173)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 13086752808) (lf 2483101701) (lf 2483101701)) (node (lf 417811) (lf 891811142040076302) (lf 417811) (lf 417811)) (node (lf 6107586587) (lf 1071977666989375580) (lf 6107586587) (lf 6107586587)) (node (lf 8523833403) (lf 130855843250256) (lf 8523833403) (lf 8523833403))) (node (node (lf 1812111379) (lf 1117010368419266646) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 990899682174271556) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321745) (lf 8560280120191559106574) (lf 6510321745) (lf 6510321745)) (lf 14167680482238152835136)) (node (node (lf 10404369013426366930962) (lf 8265105201110486532124) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12027664488512300269574) (lf 84671522357256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500755045) (lf 9445795896623801139220) (lf 66527500755045) (lf 66527500755045)) (lf 3473717)) (node (node (lf 4362313753) (lf 1112473779482869768) (lf 4362313753) (lf 4362313753)) (node (lf 13893165199) (lf 882786900220870676) (lf 13893165199) (lf 13893165199)) (node (lf 1007715) (lf 8707854084876131860516) (lf 1007715) (lf 1007715)) (lf 3408231))) (node (node (node (lf 1105927) (lf 125357412614188) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 1112473780288176148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605853) (lf 81373390077966) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492541) (lf 129757942218856) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 83417800140907063963435012) (lf 1144052856904466556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95509714830349899516968988) (lf 15570722920) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 8117261028144852451348) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 51131384569883) (lf 126457259802664) (lf 51131384569883) (lf 51131384569883)) (node (lf 8560226109437932765320) (lf 8560136001704948105224) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 8117450182627737239578) (lf 8255299691) (lf 8255299691)) (lf 3408193)) (node (node (lf 29139809902627) (lf 81373256114196) (lf 29139809902627) (lf 29139809902627)) (node (lf 6107603027) (lf 1044919785341386778) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 120958896275516) (lf 1859763) (lf 1859763)) (lf 3473779))) (node (node (node (lf 1122313) (lf 1008913530995081268) (lf 1122313) (lf 1122313)) (node (lf 1368215) (lf 1112492472388780058) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 9445426598155821203470) (lf 139103053717661) (lf 139103053717661)) (lf 139104127525053)) (node (node (lf 7822230218758660702340) (lf 837753097870065688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341883) (lf 9396355080) (lf 8523341883) (lf 8523341883)) (node (lf 125909316706469) (lf 8117414150532183326740) (lf 125909316706469) (lf 125909316706469)) (lf 3195157)) (node (node (lf 990895282651873428) (lf 1035953265466703916) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1925327) (lf 120955406614536) (lf 1925327) (lf 1925327)) (node (lf 1639378441399468076) (lf 8707854079378573721626) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3293515)) (node (node (lf 125356406513796) (lf 114358605504592) (lf 125356406513796) (lf 125356406513796)) (node (lf 12544308438262509879316) (lf 12617613372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114389) (lf 122058944790596) (lf 16712114389) (lf 16712114389)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 1008913529384468508) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 806225706689396750) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553951382) (lf 990906276626792528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466164280) (lf 9445669823322025230406) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9961593105864873598982) (lf 116561655914580) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105016045559963) (lf 1071946878650048548) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194702) (lf 9445615749340171108366) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841401)) (node (node (lf 828746454143238280) (lf 837755296893321244) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1459221259480481796) (lf 6936642379230459625480) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563847118798886) (lf 127553281785876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408169)) (node (node (lf 122608365592719) (lf 1117015866312949856) (lf 122608365592719) (lf 122608365592719)) (node (lf 5436465167) (lf 738668413609869326) (lf 5436465167) (lf 5436465167)) (node (lf 17248936145) (lf 8707745998485074772004) (lf 17248936145) (lf 17248936145)) (lf 3178845))) (node (node (node (lf 4630814725) (lf 123158389325864) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 12013649934) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 1071978766501003358) (lf 14832853203) (lf 14832853203)) (node (lf 16980599003) (lf 9445777915210640457808) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 1117015865977405536) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 936857586157355078) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490653) (lf 8560289127390813863950) (lf 141302345490653) (lf 141302345490653)) (lf 17249067257)) (node (node (lf 102815008776339) (lf 837756396002181150) (lf 102815008776339) (lf 102815008776339)) (node (lf 7896134315035445444742) (lf 8707556831907562078216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353597059760168) (lf 90170288537626) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3408183)) (node (node (lf 1297089471254331416) (lf 891811141637423112) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1712209) (lf 999880490532716564) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 8781713118765142343716) (lf 2056437) (lf 2056437)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 139651063988268) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123072213014) (lf 9932529684) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 8707529813608332689422) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 8560289170271767347292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980840616371656237060) (lf 83567179005976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 139100905971869) (lf 15973376110) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745951333) (lf 8781343814799604269076) (lf 64328745951333) (lf 64328745951333)) (lf 3178761)) (node (node (lf 51131384569877) (lf 109963242799148) (lf 51131384569877) (lf 51131384569877)) (node (lf 876623) (lf 8117450172732132589576) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 9445615755937240875034) (lf 15906726115) (lf 15906726115)) (lf 3195205)) (node (node (lf 55528894341157) (lf 90169349136420) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 882795696313892900) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 130854501072956) (lf 8389599349) (lf 8389599349)) (lf 3375481))) (node (node (node (lf 1188972292462395396) (lf 1144021519816441908) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362543157) (lf 10335739930) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 8117306060842591354894) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513899808129212)) (node (node (lf 2080579607) (lf 1008916277895102488) (lf 2080579607) (lf 2080579607)) (node (lf 12819325087) (lf 1062926487001071624) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 7305793440084505690132) (lf 128108474179749) (lf 128108474179749)) (lf 3490073)) (node (node (lf 2080595991) (lf 109963242897460) (lf 2080595991) (lf 2080595991)) (node (lf 1925339) (lf 130851011411976) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598604) (lf 8707863086577828479002) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3244369)) (node (node (lf 3154436131) (lf 2023564) (lf 3154436131) (lf 3154436131)) (node (lf 134705007206597) (lf 1062952875548573756) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 140750642741316) (lf 16980549813) (lf 16980549813)) (lf 878300893584719896))))) (node (node (node (node (node (lf 155655) (lf 1116999920173121560) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 127552744914995) (lf 31338833158153) (lf 31338833158153)) (node (lf 990909030104334484) (lf 1044942875085570116) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991351) (lf 9445723865418042146884) (lf 991351) (lf 991351))) (node (node (lf 13490135177) (lf 1135014320964337722) (lf 13490135177) (lf 13490135177)) (node (lf 8120705081) (lf 1071955127940530202) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 103363622961166) (lf 53332690001951) (lf 53332690001951)) (lf 69826438225983)) (node (node (lf 10268893319) (lf 963856087935942684) (lf 10268893319) (lf 10268893319)) (node (lf 8657575997) (lf 6936615357632695353352) (lf 8657575997) (lf 8657575997)) (node (lf 9003074085041039229092) (lf 8707745989688981749780) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326235)) (node (node (lf 4228112399) (lf 1035937877538422836) (lf 4228112399) (lf 4228112399)) (node (lf 14832771277) (lf 9445723832432693313544) (lf 14832771277) (lf 14832771277)) (node (lf 13503584176538450182222) (lf 9445795899922336022554) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3391829))) (node (node (node (lf 1597579) (lf 107212987432990) (lf 1597579) (lf 1597579)) (node (lf 4228243471) (lf 1112473779885522958) (lf 4228243471) (lf 4228243471)) (node (lf 6376104027) (lf 15570403432) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315186360) (lf 9445732873716808532038) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1171593) (lf 136352865214584) (lf 1171593) (lf 1171593)) (node (lf 1126003273486450842) (lf 12617441340) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 120955809267726) (lf 53332690051153) (lf 53332690051153)) (lf 70927023611969)) (node (node (lf 1269787) (lf 1035913683047809052) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 8707529810309797806088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608413863) (lf 8781641052375011262484) (lf 128108608413863) (lf 128108608413863)) (lf 3309867)) (node (node (lf 999903581552427150) (lf 1144050658216755320) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 6375989263) (lf 999877191997833230) (lf 6375989263) (lf 6375989263)) (node (lf 17248919761) (lf 120957285662756) (lf 17248919761) (lf 17248919761)) (lf 3162463))) (node (node (node (lf 10000375941) (lf 139651063988264) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337380) (lf 999877188910473230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 1071986463082397804) (lf 14967070875) (lf 14967070875)) (node (lf 16846250171) (lf 129757136912476) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 1135032463510175844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221912093) (lf 1044949474772582480) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504023779) (lf 9445777878926756741134) (lf 15504023779) (lf 15504023779)) (lf 17249018081)) (node (node (lf 8043618172539877081226) (lf 3087368232) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128106595147973) (lf 90169080578056) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 7231970438291049119770) (lf 15638241481) (lf 15638241481)) (lf 3359035)) (node (node (lf 303139) (lf 990890333439754248) (lf 303139) (lf 303139)) (node (lf 22549364817) (lf 846761401736724506) (lf 22549364817) (lf 22549364817)) (node (lf 2023651) (lf 8560172059089269456956) (lf 2023651) (lf 2023651)) (lf 3309933))) (node (node (node (lf 13355786375) (lf 125357412614190) (lf 13355786375) (lf 13355786375)) (node (lf 2023609) (lf 999897533499818004) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 7231817309306648477710) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 9445777921807710224476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 117108525703317) (lf 837753097467297816) (lf 117108525703317) (lf 117108525703317)) (node (lf 138551150149788) (lf 1071986461069115443) (lf 138551150149788) (lf 138551150149788)) (node (lf 59930162274341) (lf 8117306064141126238228) (lf 59930162274341) (lf 59930162274341)) (lf 3162383)) (node (node (lf 121506572230797) (lf 109963645501484) (lf 121506572230797) (lf 121506572230797)) (node (lf 1695949) (lf 9445615746041636225032) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 120956614574106) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 125906229436579) (lf 107764153155652) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132995625029) (lf 999889286625738788) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 8560181070686570725444) (lf 8389566549) (lf 8389566549)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 878300893853155356) (lf 548883) (lf 548883)) (node (lf 3959808045) (lf 129754385711212) (lf 3959808045) (lf 3959808045)) (node (lf 1098999269653250196) (lf 990900779068653638) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2040055) (lf 8707908145663846449220) (lf 2040055) (lf 2040055))) (node (node (lf 1269899) (lf 117660831105088) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 882803944261713956) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 8781496933888400261134) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 140204578824415)) (node (node (lf 14429708439) (lf 85766202294300) (lf 14429708439) (lf 14429708439)) (node (lf 1614019) (lf 8190993954647226564616) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 8707754996888236507156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244321)) (node (node (lf 86441664369572064459407374) (lf 1144024268998164538) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15906611405) (lf 8707908112678497615880) (lf 15906611405) (lf 15906611405)) (node (lf 140203773485287) (lf 8191201135623248773156) (lf 140203773485287) (lf 140203773485287)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 1135014319085289502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 434227) (lf 882783596854009870) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 999920072951316572) (lf 6376087635) (lf 6376087635)) (node (lf 8389615707) (lf 122059750096976) (lf 8389615707) (lf 8389615707))) (node (node (lf 1712265) (lf 1026937276360065108) (lf 1712265) (lf 1712265)) (node (lf 35738222026797) (lf 1062952873400696883) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338129) (lf 130851414065166) (lf 6510338129) (lf 6510338129)) (lf 70926620958785)) (node (node (lf 10404224882845128286226) (lf 1026930676673052700) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8412670172895966150788) (lf 6936669400828223897608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 8707908119275567382548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413)) (node (node (lf 4362330137) (lf 806222407751811080) (lf 4362330137) (lf 4362330137)) (node (lf 16040730831) (lf 693635715870965780) (lf 16040730831) (lf 16040730831)) (node (lf 1908945) (lf 130852890460196) (lf 1908945) (lf 1908945)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 13086752812) (lf 13221666949) (lf 13221666949)) (node (lf 101716973625493) (lf 1062927585371848718) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555817045) (lf 6936642382528994508814) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 129757271130206) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 46731190542357) (lf 1144040762276560998) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810925) (lf 14764925020) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007331) (lf 6936669407425293664276) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 6241361947) (lf 13422297128) (lf 6241361947) (lf 6241361947)) (node (lf 128106595131529) (lf 7231970428395444469768) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8707709964190497603610) (lf 7449976939) (lf 7449976939)) (lf 3195197)) (node (node (lf 15235063971) (lf 1112518859460280328) (lf 15235063971) (lf 15235063971)) (node (lf 1712329) (lf 10335911962) (lf 1712329) (lf 1712329)) (node (lf 2056403) (lf 108864268189756) (lf 2056403) (lf 2056403)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 107214463828020) (lf 13355901063) (lf 13355901063)) (node (lf 1564839) (lf 1153002877058211860) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 8559982882616152113166) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 8781695136252470034526) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6641530511650192507012) (lf 109961363701784) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8523358271) (lf 846753704886894600) (lf 8523358271) (lf 8523358271)) (node (lf 128108474425541) (lf 9445471637450629873684) (lf 128108474425541) (lf 128108474425541)) (lf 3326223)) (node (node (lf 121508719730837) (lf 126457259802668) (lf 121508719730837) (lf 121508719730837)) (node (lf 1679499) (lf 114358336749576) (lf 1679499) (lf 1679499)) (node (lf 1639370194860933164) (lf 130852219371546) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195211)) (node (node (lf 125355399856260) (lf 135802974732358) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327672045589) (lf 1153011673956614180) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852433461) (lf 8117504248913009967172) (lf 7852433461) (lf 7852433461)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 109964250284060) (lf 1204357) (lf 1204357)) (node (lf 1342130966965354530) (lf 130851279921262) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 122609976631495) (lf 1071965572361470022) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 114362497499206) (lf 2039929) (lf 2039929))) (node (node (lf 1216014782356905990) (lf 136352529055808) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4228358203) (lf 1112503468176310308) (lf 4228358203) (lf 4228358203)) (node (lf 123710025097375) (lf 8560172033800502018062) (lf 123710025097375) (lf 123710025097375)) (lf 9445881521099733975230)) (node (node (lf 3825410069) (lf 810733699129049116) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 9445372551661757775880) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 9445669795834234535956) (lf 61029942616135) (lf 61029942616135)) (lf 3309861)) (node (node (lf 122606218076303) (lf 139651399532608) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436465223) (lf 9445795890026731372552) (lf 5436465223) (lf 5436465223)) (node (lf 1958125) (lf 107763145932836) (lf 1958125) (lf 1958125)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 13423370280) (lf 4630585349) (lf 4630585349)) (node (lf 1482931) (lf 1112497969141694478) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 1153042460282191964) (lf 8255135771) (lf 8255135771)) (node (lf 8255135803) (lf 140751448047696) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 1135024766928781398) (lf 5570207763) (lf 5570207763)) (node (lf 33539064504349) (lf 999906881429028932) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838173) (lf 8707854072781503954958) (lf 8657838173) (lf 8657838173)) (lf 141304359002361)) (node (node (lf 87421711769747) (lf 8412724189696705167388) (lf 87421711769747) (lf 87421711769747)) (node (lf 12027736546106338197510) (lf 8117261021547782684680) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 6936714446720102334490) (lf 57731273498665) (lf 57731273498665)) (lf 3506485)) (node (node (lf 6510092317) (lf 806234502379896840) (lf 6510092317) (lf 6510092317)) (node (lf 16040845519) (lf 936830095749414932) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 8781641061171104284708) (lf 811091) (lf 811091)) (lf 3457383))) (node (node (node (lf 1006706695) (lf 126456924258348) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 806234503185203220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057749) (lf 8117234003248553295886) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889361469) (lf 130857453863016) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 83418980732527781374738436) (lf 702645107706527768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399665309) (lf 15570231400) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930162520133) (lf 8191048004439824875540) (lf 59930162520133) (lf 59930162520133)) (lf 3514795)) (node (node (lf 4093878293) (lf 136352864600104) (lf 4093878293) (lf 4093878293)) (node (lf 1044949476249747592) (lf 8707709954294892953608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909419) (lf 8560172040397571784730) (lf 909419) (lf 909419)) (lf 3522881)) (node (node (lf 29140078370853) (lf 135799619289108) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107619411) (lf 1062934183850901530) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 122058407919676) (lf 1728691) (lf 1728691)) (lf 3506547))) (node (node (node (lf 22541666164743) (lf 1026927929504596020) (lf 22541666164743) (lf 22541666164743)) (node (lf 2023575) (lf 882803943590625306) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 6936714440123032567822) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345131228)) (node (node (lf 7822230220957683957892) (lf 900822190256504856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243487) (lf 990868892963012616) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132933) (lf 8560136008302017871892) (lf 130307766132933) (lf 130307766132933)) (lf 3277077)) (node (node (lf 990895282651873420) (lf 1117018059967332396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1695883) (lf 122054918258696) (lf 1695883) (lf 1695883)) (node (lf 16980484331) (lf 8781641055673546145818) (lf 16980484331) (lf 16980484331)) (lf 3342667)) (node (node (lf 1368103) (lf 1146931) (lf 1368103) (lf 1368103)) (node (lf 121510330785989) (lf 990895281510514748) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 127556503011396) (lf 16712114357) (lf 16712114357)) (lf 3211649)))) (node (node (node (node (lf 1335431) (lf 1026927927893983260) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 666610818162524174) (lf 7315365933) (lf 7315365933)) (node (lf 1108003719927611542) (lf 999913475881549904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284712) (lf 120959567364166) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892837519) (lf 117661167542358) (lf 13892837519) (lf 13892837519)) (node (lf 138001394393243) (lf 1071946879254511652) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 108861181181966) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023841377)) (node (node (lf 84122707067016) (lf 109961632284700) (lf 84122707067016) (lf 84122707067016)) (node (lf 11953940565910645915652) (lf 81372987424776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777123) (lf 129752305074196) (lf 131407277777123) (lf 131407277777123)) (lf 3457321)) (node (node (lf 855771350710796430) (lf 1144037464077221984) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6375989319) (lf 846754804666957838) (lf 6375989319) (lf 6375989319)) (node (lf 2105583) (lf 8781532974780047196196) (lf 2105583) (lf 2105583)) (lf 3195229))) (node (node (node (lf 9463472261) (lf 125357412614184) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 9530433550) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 1153043559793819742) (lf 16846135515) (lf 16846135515)) (node (lf 16980598971) (lf 9445795929609149972560) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 1135030264486920288) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 1062958375723958342) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 8707863079980758712334) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249067233)) (node (node (lf 6862900449933387776138) (lf 6862999530218191224862) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8486430125394151096454) (lf 8781343808202534502408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 8117306067439661121562) (lf 15638257893) (lf 15638257893)) (lf 3424567)) (node (node (lf 1297089473536049180) (lf 936847137911209992) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 184724396580942) (lf 1044916486806503444) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 9445795905419894161444) (lf 2007267) (lf 2007267)) (lf 3178861))) (node (node (node (lf 1543626759) (lf 107214866432046) (lf 1543626759) (lf 1543626759)) (node (lf 1515699) (lf 12013699092) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 8781316789903305113614) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658288700) (lf 8707863122861712195676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516071190675) (lf 1008889885857480728) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916332548252) (lf 17181892736) (lf 103916332548252) (lf 103916332548252)) (node (lf 59930430971973) (lf 9445426601454356086804) (lf 59930430971973) (lf 59930430971973)) (lf 3211529)) (node (node (lf 86322065875085) (lf 1008905279020367916) (lf 86322065875085) (lf 86322065875085)) (node (lf 745539) (lf 8191237149027105013768) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 108861986488346) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 88253503491431971867082756) (lf 90169349693476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698602707) (lf 891802895568650276) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 140750105870396) (lf 8121131109) (lf 8121131109)) (lf 3408249))) (node (node (node (lf 9740061028098481635332) (lf 107214866481210) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825639465) (lf 990890334647713818) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 8191093037137563779086) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9335178535360133824700)) (node (node (lf 5838675991) (lf 1135017067461705752) (lf 5838675991) (lf 5838675991)) (node (lf 17114325179) (lf 1071933686255829000) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 107762072190996) (lf 134706081079493) (lf 134706081079493)) (lf 3162395)) (node (node (lf 2080595983) (lf 1008905279020466228) (lf 2080595983) (lf 2080595983)) (node (lf 1794187) (lf 8191345235418162102280) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 8781650062872800903194) (lf 1957999) (lf 1957999)) (lf 3260753)) (node (node (lf 6912598055) (lf 120955675050035) (lf 6912598055) (lf 6912598055)) (node (lf 121510330671253) (lf 891820487754694724) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 8191345268403510935620) (lf 16443547861) (lf 16443547861)) (lf 107212584779800))))))
set_option maxRecDepth 524288 in
private def p26542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c460458f109e1b0f847864ecb811e3b2a760c60f1d813afe3078ebe8287023c0a1413f811e04fa0a2c08f0289051e047814686870c441a1433b86220cea73dc08d1cf5028604680a08d27184434942a984720aa2153c239054d1a5630886948283023c0a043e386260f8a049c08b0125189630786248c43183c310461f8c1e187a194c30f06511a663088698818f08f40634257846e095a298c6130a6114b6309852c8a5f184c297434186220d0219ec3110679134e18a84d2864f0c3c193432f861e0cba196c30f06590cae187832a83a308ec0e84e778c2a39da20dc6150835108e30a8422883b185420e44218c2a1082792c30f1ef5172e2e58f249e2f0c3c78b472d861e1cb27bfc75d0dbd3df626a81ee9ef701441c483fd0a060cba7bcc3b3070538e621f8e388f9b1ea43e64f7789de13ec2ec4f7587123dce187835706551c2614487089da33b441064f71863a3dbe3e1856e8dcb1d443724e9b8cb611820fac25d0b723a6c39e41ed83ea00640f64f6d832209e271cc43d0bb1386670c839f074238e23d1c7a30ae51d1639387048e2309743ac87448e031fac38046e38dc61c426e6c30f00a20caa6e2cdc50ca63732794c08f1e5139f611c8e7c8f97224444d86a3112d1e863d087cb0ec13dae1f68c549e93196c2b847219e921c82152c23905fa0a9279ac35d06b6196c79a4f69896e11827b3c23905493d9632a865b19753d8e2ec8f45062a0e0a7b0c23f01e93d7e09a800d042d3d761ed85d89e6b3cd42b847d38fa616e27adc04702be3d6605f80f69eaf007c0f74f5589aa15ba371c7cb0dc53d4e22f8f518f3e1dea3e0c7c10fd61dea7a6c3891e991bd636f80838fd61bd2040c0830002020277bcebb09be3bda7a6c30f1e9a11da7a7c3fd07ee3d127a6c3fd07ee3d1a7a5c0b502693d263f4875a8f271f843c942a384720a8a37fc6ff0fd21c2a389c7510e253d1e7a283829deb185477a4f458ac615842ec4e1b849e09e270cce251c360e9470c4e2587360e647124f43816a03527a0c43b1e623b9c2504f3f822203c279ec63f05451d3e18a85d88e9b1fac3a742d385a61c843f4874c9e773af43df4f3986b63bea79bc7cb0e211e7e3f5879e883f185420f4f358f8a3ae42304f3388761282798c43b0d1a12f42504f2f82b61182796c30f071a012c27e832a9e57023c05f8eca9e5302fc22381409e4f185430884a29e4b09ac2ea852e8e071f2c3814f23896a308a335c04501111986330866b0bb13c860338349067d1e8e3e387a29e3f08f411d802e9e3b12d47214f1b8a460d1c19f4f198f061e941e0835b08bd008e01180170726024a78bc04f07120ffc1944f1583f639ca789c4b5078d1f1e3d487c69e230e340494f0f86ea0df424f4f0d821a107276cc61105fe3b6234bc6110d2d039611b80e5051e095a785c07b0dcf1b9c3f486dc8eef1ddc1b24f098eba1dea311c60f0c451b863ed86e08c4f183c3134f078fd61f02750c60f1d413c161498ea09e07039c090429b846204a414d4f0184620a6a77fc3d109813bf6219818d02613bee05a81309df31ba43aec7eb0eb93bde3e1831c9deb0f6c20f4ef38ed21f6c3754eed8f4e1fa43bc47338fc21cca3f8c0d104911d1e3f887469dc7077452b4e8f8bf23b8a3c7c6070bc239fc30e8eed0f1d1c26106825d1d1e1c6a207c25d081e1c2239cc15d17a11b6636c8738849308bc1244ef18c2218e434947878fde1e1a777c14b02b22f4239dc25d0c3a1cec776c7f10fb91c7e3e7871e9dd73a441244ee985823b8212dc23704b53b9e31c86789dcb1c7c3e787e29dc715ec33c4ee18516181c11785e303ae187412381a58e621f7a0d0c1a104e2069276fc5cd0ced1d5e36c87569dbb131c2824edb8f2a1ede3e787b68fa3183c2fb82910c411b6e36d87d10b711d563aa87318fde1cc276cc6450d2d3b5e36d873b04b91ece3f887b29d3b3a7473f46fd8ba209e236bc6d70df93b5611c86110c8a176212ac23704a9096611b82589da707641064ed18f661fc438d4ecf8fe21e3a101c1cd04051bde3e586f69d9b0f6c2054ecb88820502340c2390546171413c467d8d0216f433e4ec98c2a04241ed841c854308e41504e798bf619fa287c6130402133c29745098b7a173c20441258a1216fc287411f824a099408f47bd8bfe1412369c6d30f791f0e3e1875f8fb61d7a396c04b1cf108b6116825d0e5a103e3f0873e867f0c4419f4407880e17042074ec78b7a173c2024ec58212048a761c0eb08153b0614986269d7f17cc30f4ebd8fd21c82391c30b09be00dc18e46cf8d9e1c8c1094ebb89be15ba75cc7cb0f413ade18584e706393ad618584e7007a0c72759c035041201f2393c6d30e4d3ac601e830b063a0794757c7630e2f1ea438b4ead8cde1762755ce8304253aa63f587229d4f0264741ce830e453a9622383829d47017403e4ea18be2188a74fc4151d3b16e43c88e9b8fde1f4a3b3c7e90ecd3a6603e8e978e2a1fac36f4e958aa615ba749c2471d2309743978e8f8fe21cea746c11503793a2e031809892df145c4b746bb860218e435d4e898fd21b9a743c7e90dfd3a163808e838fd61ba2740c4e10add197e22b85e70cbd39fe1e984148d77184424c86bb0d2d39f617f8645054939ee1dd80a09cf30e341954e778212107273ac27d055a0c22739c4c50a39) (q (ReplayFast.packedGroup 6 0x41fe83f83369ec302cc7b0466d8cda11da844c50103d93dd62808f7483c3071c0f050878ed21df2842cf5108c53f167e28f44a10710b43a150818f32105283fc5371d4541f618884cb098e00bc1a0833f07623c3283dc4bd08f941e61d88ec8a09f0c448274721807a1c8475b507787620cfa83ac447034d41ce3ae831aa0e31bbc3bb4ef9806e0e8c7128ef9063941be0cb8f28813f0dcc04f8e74a0db012c7884717863a1d8c3b287170dca0784004807ca0d70d5c39650698546191c1c150678c9615f2832c63f1ecd418e08880f49d5f3abc0f0506185e208b27e7c3a11f9d417e07681eca0bb1114221903a863f00f4273831ea0b7154c39f505980c60e8c04b4f3f806e0c6c79f807aa0af10ac2148037066a01ec07f90569e7f0f9479f505786360c7419a833707d6131474f50558aa61d0a7edc34f1fb5414e1ab8f16a0a3123c208833ca09f0ecc7a342138aa6084a826c1451fda05027d6c3ed1f7a1e847d6504b85061862823c22b1d151bde3b087650dee1b9406bd04701ad412623e84790bf618ec2ec5047800e01ea822c0b52025410e32282ff0d293dfe02b803b1fc63dfc7de504185fa051281fc22b1d4e3e1a7dec03b1f7940f60bd81bc8dc71b8c0de4ffd831212ac7fe440f8896112481d418f881e063a81dc4f309fe176281cc05d00663b0c7d48fe2a06f3ae41b250358dde1e92819cf871d063a2a79cc03300ae3f8c36f86dd0e023a2479c44cf82fe3892100c201099e0742818c3491e2d40be212873e8843043c210502d8bf2141a815c191083940a61d2873ea04f0a3c12b502587f23f62811c0a10337066c0ce82789f5b12ac7d6502182f6128a80fc163203b02fc0a24fe781ee06447f3501b8706051432382a2a03310ec23b50178182105c1f15015822206f20f3c1e7005d404e0c1843302613fc62ab821280d301a403582789d870e847614f6d832a3db221bc0bf1fe239d221ac435086e0fd4808c78b0ee1403e7ec83829fe305140ca8ff0a01b0f4c26283f509d61ebc3c4500b87a610541fa87870f2140263f684a2a00f1c443cc84150fa610a422f46ff8dfe06f2802c3fb1e353e76216817f1f3a04c2752cf451d49400e251849f0d1a130a800c1190e221e627ffce8301353f761888fdc9ffb3fdc0de8f370dd91fbe0b187ee9ff7010c0444ff7874e3fda79cc17f1e72025a7fcc0b501ad3fde0c480969feb153c2b74ff38ab63a960478ea49fe31ec423f4fef88fe05147f6c2fd0f613fae1048ea29fd303c407b81051fcf0a3c0914fe580ae01ea7f1c11500f51fa61d987e89fc30e4c7efc04901253f762ad8f789f8f17dc7e34fdb871613dc7bd4fd98abe15742ec4fd781de03c430182549fab180412d4f878aae071c7c34ead871e0e0c23e855f1d593f4e71c85d90abe0e0a7e8c5570e7d3f3e2ab87429f9b135418e4fcb861e0e2c1c14fc98ba6107207cc38b01f13efe1d38fbe9f8f0a443114fc581820f8a7e1c02903dd03e62808dcc81e703e400b80f28af30e2c27984ff064a38e423f857907053f063da879b09d53efe0c680969f7b0fb418d4fbb80a214041974fb9898e14ba7dbc3a9045638627dac3db08393ece2d2850a9f631c0c1b24faf885a04d27d6c42708bd3eae271831c8cf717ec33d4fa98ece1b727d3c4e7038e15cc79d82129f4b0f740634fa38d1a12727d0c64905493e7e74480969f3b1c0c37680969d573aac04e4f9b838e084a7ccc52306753e5e270853c9d4b0edc7524f958bfe141a7c9c3e5065d3e46033802e9f1f154c0e386d50eed3e367bf831c9f17084c394877689e3073c2784f898f521ed27c3c22b04253e1621387769f0707340174f81885a04ca7a5c3fb0bb13d06027832e9e7b0d8c2304f1b89ea140c2ec47f59d0e10b478d81308de71bcc3fa4f319d0e10b409a8f1b801e1cfa78ac42d1e953b0e28b83369cff0cdc2c4876b8f9a1daa73ac0bf028139ce1c4804f07fe0cba712c057012d147e1d9833c89e313c428f84d29c33015c04c47f9876a01b405047ef817e03c23f6c64505fe0a8a3f5c007012d1fa6291833e8eb301b43ac47e1876e3d023edc39707851f663058f148faf180c76147d58c1639ca28ec60b0a390c6e185831a863f0c2c18f431986160c6218ec30b0639105630684148fa7183473f461b8c0e186a30cc6070c311876303861c8d17182434546898c121a22199c30d06650cde1868336848f08bc123424b845e092a19ac30d06691f3e1748e748f6308e479e47ab9c320e5c712475987663c6a3a8c3b71e6102ee3ac80ba8de71f8437946d58ea21b52394c7510e511c663a887188e0f1d4438346fb8ea21bea377c7510ddd1d0e3f5874280271fac00947158fd61c5221cc7ab08711e5e3d587968f171eac3c547af8f9e1ec2395c7cf0e551ea63f787d28d9b1fbc36647a78fde1fb23cdc7ef0f5d1d263f787488eeb1ea43fc46d18fb61b423b4c7db0ed11cfe3f4873e8d971fa436547738fd21e9a2dcc7d90b711dc63eb85b88edf1f542dc44398f3610e21b2c77306c91db63b883648e871dbc1b247418eea0d9239fc76d06c909763a1825c8e7b1d0412e46f38e7e0972378c73d04b902ee37980ba8d9b1bc405d40138d9a004a36ac6d500251b4636880128d971b2c0094f718616137c01b8f709d170e8c7454f7b808a0caa782c60f1e09) (ReplayFast.packedGroup 6 0x176c2e08939126e24cc48c82831cee24d41e983f50f1a1e1c36c87df0496138c4ab42d59b92382c38683070962248a042c6730bf619bc2fe8e5b02520e1c1c482d5010a37246f8870d060e12e449140858ce617e42fd866f0bfa396c09485f101e60b541c8838706d604442ed808517fa24144a7870f0dc22bf461091030972016c49b891f0101253e1838111038612e4719491f92722464141853b03b60834820824a920b02c4183814d18422f5c25c8e7520de05ec61d81c107323cdc46dc77f0781021604280f7017e376c0438307123e05345eb447199f20c1c21d84411a56336c258814d12450b561c88bc08253396c2fe866f0bf619cc239812905aa11c4079c0f31a3d11c605588fb0156444c1838bfc85ab17ec2fe81291cb619bc2fc867305a90f361888f7885ab11cc079847105aa2434193832f079a012c68f88db11f7055c5fe48db91f6129447988da91f7374c5b88da5022a236612288d891e71e0c3898bfd15fa0c1c08a81c291b712941e342d581e60b5468f88f31bb60c1c46d48f3822a2dea16ac0f305aa347c252815717fa2d5c08a88f3079a37440528c8d00ae0e7485491028dcf015c1ce8e250dce440a479c15716ae04545fe88f3015a253c6e848f391e6034c47d42d59b92055c683412988e211cc72d85fd0cde17ec2fc86730c960b5448281291bf11c360a68c091eb63562094c6730cd217e433785fd1cb611cc23884670bb6192c2fd82d5120a044425285bd0e1a0f3408f8f5909820d4c064897d1326042424a81231cea09ec7b38e33078e1e043be87830eea1b8438986b30382070c30482fb132a2abc5ab8d4f220604a40be805b1dd625ea4cac4730bfa0aee15d82b0932738cc1d8864b078e1e043c187750e261acc0e08683204125f61838dda92d301b41da833c92bb0ecc7cc470d8ce617e433785fd1cb611cc238864b0bf60b5408884a50e1a253c48f8ddb12fa0b344b4494f860e2d5c01b83c703da1dec3be8d910eba1b8418e808103b607644ae470d8ce6396c4a783070e19253e33985db0c9617c42fc85fb0cde17f472d847308e20b5408f80c913262654878897d129e0a2c0ed824b22371cc43ef89569eb309c4130812287930cf41e483b109812416739811e8e1b0f446e842d5810a0b54386814d02ae02ac5e08f5917ad1c360558bfc85ab021c0428111094a376c18381c30e1a1d34482892505aa024c0f68bea85ab07640ed82d4a2330e241975117805207c288ac3a321a5444e46d891701a22482888c39d0781443e1c483269cb719bc3348e5aa21b19d43398504a217178430d510988da17ec33b507789320c0434c495b872205c4049441f883e41dc20e490f9e362436028832e85770b1c16682bb12f50ac648682b112160ab448742b1921a0ac415b895aa20f015c7cf807c921b24344ac82c312c943c64ca89930a76253a7c6c0371f1a440a083c0eb21e1040e0838103005d441678483c0a20700dc03d5101873a026287fc39d00ae3c2e7858098a1fb1de41e150fb89ce138460350f98e061dfa87bc77b078543d626f831c95e7015c0318af2a1e714a41a150f18c060962877cbe909ce3102876c39d013543ae03183a3013943a61ce83c2a1cf3c241e150e580760c6a825c5e32095438e02b807c80df01bc19f50e1809a03ba77ece851df9437e2a7839b0e7d127e0bd849ea1bb42543bd875d1f79436e2168460a1b3109c1cc8742a1af0ce42c8448180c60cda23dc47b06d6120279cc14b1e710a9631f82a4a1ab3a1c09750d380c60cd23d0c31b0f42117a868c553042d433e02e8334a19b3c2418d476f8e3e1dba865c1eb03de15143e850c9888e050a31ec63b0c7a0e0a344c2f90d11431e29a87d4934b005400f81f293470d2c03387e893430c3c1c4838292af178c30e46358c6a3c024aac2dd01c90a9609c82a492a726844ab89550a6a254a4d0c9a30a7614e44d049a3934a14dc4d150c58e463dc43af835d0efa0f0a861c39d0786426c04c50718c721a5a0c6c18d086641c404b50c188760edc1c14f7580a23dd285fc39b078542f602e90bb9d8642e684387daa16f12cc1df50b58c9611da859c2350025072e1ba8f0f093a0c0434a41c98396072438e50918dc23cfa82bc05d084e415a820c71f0e693fbe8208e748e3b083438e84ea9fc73fbc0a0479b888211e238ec79b0e3931de63b8b509e9712f47d14c7798ee0d4a788c04702da024a6c7c0331fc534de2018f4a98ef0d5c5fa8dcf1ba2424402e8397215a3c4401a8f611b1a42543bc80a51d1231dc7128ff702f605fc6c78d372163111c857c15f1ce93d8602584fd215e0cba788d0ad00ba0e5c186804b1baa12d484a877b0efa1e7c370807b02223d8419783e51e2205240af845f085a3522857c1ed01da024a7b0c71509aa0c9427e84f71b16376c0e3821d03ca3d8400950ad809605b47885091a12200cc679509180ba33cc8488fe2a1571df43ed50a9a11e0f02853c44102893e8e1db8fa29f3f3e7c36e50a58ba61592851c55f0aba0ff41fb85d8a143071c009509f896a05fc84ec39d21320f0284dc6ef0f0542663bc8e891c491f2610e87c8a12f05fc04b5095896a0f023e4c55309c215bc0f087198e321f22849c0351fd642463ed908f8dca1e0a846c6cd0de1422e2a9805d072e1f6c3bd87790efa3c1c3b386e10ade))) (q (ReplayFast.packedGroup 6 0x363c00380d4a2c30174761515f8866060c099515d846e08e4172515b847a08e40a25159817e0584026825101ed455e18d8f099e120f1a8aac36b06fa15f28a9c77b12fd45463948782a29f0d6419f514d803600b40f5514b849a07b28a4c0bf028d451e1b383750af909563008254a28b138c89a512d863a3c244bf507d84a207b22c1c35d0b053abe01e8eae8e9b05543a645c78b8e41f20c6c3a703193e760a78f9c9f4f08747d3465d8bca19727adc22b1eb525961d3896489630e9425850f3872e425285bc39b216d262e019912c834b0a0c0d24361885a262a008c01106c13d861c68f609f5700f47d54f99806a3eaa05dc23501751b3611a86cc89a313442b24c49850631227b7c2ef1f3112061d1848092af0ecc87946358506255a17ac2f50c693c560a98f148fb314dc3ec4f119ede0c72782c3911e213a6e1c88e9a8d871b0c782479b80961e6a238c38d08e1041e147810692ab17f44aa4ef582123bd2278c56109e13c3630a8f0ca28708c411991418aae085a89fc4a508f944f689c83c2a27711041e651399e120c7289bc675224944d618e91339e1242fa776c4510ad9123e213848e8acb191c2b24583884e129c2c1897f1dda1242898c6010a093cfe0268f3e9f5f08d41188faea25f010c0f74985809a261236ac39d061608d41198057006e0f0c36a8782a25b08d41178ef09e57058c795512b86923dea894c05d2205449e1cb8922a24b11040b4847e9f5b05647d651238526188a890d04b21f2411288fc3b1070544761c7847881bf037c017504b8732412a70dcf831c35446e02b8ff6a227058c79f50ff87061d3e189874ea08b052c82250fd82be02fc79f506788c2153483350f186b60f0237dc4b5006e0fb408a81591e321b9437d80d6a1a7057c8374ff982963fe2854c05d1b1d426649987da8f9300d43e44f478bea187a232c30f07ee11947a3507f869a13f44a1439f861a109c1cf873ea0e3126434b47c984121f227b9c04f1ee5236e22f83991d72236a494c3a712513eee1c58fbaa0c301141a48328a0a3082401a89949d2f0e7484c90948e1f0e4438741df9d2e077a757ceaf0639412e25783c0a0430e7484a4fff884e40a277bc30b1ded069662481a520953fae1c980929f070c440388f829f5304240904487890e23ea7d0c60301d6409a32ec2c90ad6197230cc5df0a760a2c30c4f9f83f20832624c5e3048d23ce2f188f297df312410e8bee9f331a84345c62b0d153de67e381f09ecf022c6154211843a2f8a09acebd1d0e08541088363001a04d27adc3a91ffe3e1a6b4c1891ad13b363018ecc8c4b17dc14886249eaf0a442fb82549de3045406a4eeb8f8215c2772c17f030632a275bc00b01313a8e021824d03d53a6e0b88fde9d1b059c04946738ce61762138c05904e1374e74490fc9b9b05647464dc9a11e0f1a4c9c05d13261f6a6d2c0631d851d3614c85571e610b4605a80830e021d3406a812f035e0b426c8cf5108c1353e1bd802e80bf017c0c2809681cb17dc0724cf99f3e01ea646c0151ead308600f850f067d2f0601a8fea96af019c19f4aaf898e14b203fc07f0dea03524cac39d00ae0f0c4c9d08f00f91c1602e8ea31f523b0a1b0c35f001e0d844c582990e0a2636393821693170a640aa8134930b09440f547e980da1fa24c1c16120dd12c62ab84b092ff129c1cc83c492fb08ac87f497b808a0cb24b5c23105e61c424b2c189220d258e0c38e2492bf00dc3bd87790efa1d743b386e120fe0c724a7c39b0789249e1d1892692870e146e64941a1ce43d249dc1ef03da073c12985d886cb154c10f829906ca1d043818727026a00348684939807a3adc3b187270f8e139c0e3821d0aa63ac48688573047e0a5432582e4926f10b40a78130926b056c25584271d3524ce3e0856e925700dc18d4929884e1dcc74484ab1fee062402a9050924f1d9c744806321a6025c208849e924b0e3c1be857708fd248e02e83369243192c2b6491f821e107248dc385068a0ca248cc0c507c524462fd84088cdb10ec25e866c920f418410b4905868e373247dc1010fa523ce141861a8f370e34194470f82ce1e6a258c6850b0d021633785fb0bf202146fc838908e230a2042c66f010a2dec0558c28810b02143378e33015a30a2042c4b1010a396c1838157022a12e40e18f370efe0f1a258c0851cb619bc33984b11ba601d401d811509720b5464680a511f623cc1e344b1815a2ff224ec43b07621272238c04b065d0b5602b839d059b42a403d40858cde021468f816d18510ade0bf8d6c84e3016c76b424b8052006407a41ad841a04a6772861c81e702ac59340858252396c2fe866f0bf617e43348673089a03cc0428479087611042388e7305aa06b45fe8241808e024a0d6c5fd048206b4125897f058e257a125c5bd05860adc4c58f67132209c41308087024506b62fe85f1049606b44c182c712c506b616182b7131a3e840d68942849717f435786a304960adc166896b1db22592125c98520e20c040d68940848317f42f884b10482246c3578916848317ec2fc85f10482092c35782c11221092e2f885f90e1e176c49482830d46092c88d85351256249c2c68ef084830904387c93b0d5e2492120c2410bb617040ed84e303ba244473b86af0c3a1f7c3c3890712421c361e983f4896317f42fd85f90be2) (q (ReplayFast.packedGroup 6 0x452c7b68524a4d310c420a40658ece153c1d0830d00c9499e85f877b0ef21df43ae87670dc2499682b9054983f307c4f8477f8efe425285ac3891e4a014488c84d509ea15b471c90b4a4831b6c3d684ec81f30d5c07c51b189aa24828c4c63d0bb11f0685b87c12421307e60f86e10efa42fa60fc05d236127d62d484c293e3029c57a46cd8f8e4622343c4f7064d0f6610d926483170f6436687910de2105434384ab084e062a3b6cdd1183a03241d0830d2482155c60f86dd0eb61db421682990eee1ca4927476d93ea27c40fac03d06360f9c18e84db09d2071c2ab805d07420c3403d807d0232044c10292670e4a1db4927842b03e9499e18d83e70aae01741d0830d0ed21b4482b86cd1f1608a43784c1f8aae49046e88c1d07420c3475e90290e7e1d349278c1f084a2f3414a819702ee41ba382c0350e09499614c924ea4c710b40a78f688e0b082438252618ca6482a92fc00d04314976145820ca4b7196c23146f3860a1bca92cc4e11fe924ce10e855309c224cc1df4fc98a1e07447e48342a4af12e41e25255843a2f72929c84b03b62152928c03902ae091406a524f838e4502926c24503c9492e3e08ff4a493087c90d52478e8a04ba534ca6b14d209e28a2c03d228949168998eb4a48712d461852418436374291fcbb91f7a308a91ec0ab17c525de1cd8399187925d60a68bf4929325d44a4853912ed3f5e0828fd68dfb076c6d546738cce19ca2e2c5c50df904ce0978133001a0d8c10b523b80ae363a901c1ed1f86480a3f5c17f0fd624da900c16f243d249618e831b09aa0f944924f81872e0f0251bc17f1f010eb61d684bb240128d651a8a370bb148e61be847ea46f0e6c6605235874e33e2919c17f126d48c616c80f6a45f0d2c19e4f099e120c72916c18920b1121e240911520b23a2c0ff87d51db6121a8f8c23d23e148ae2d68cb0a4530aa41705227846e08ec0f5438787ca0e1a80cc17f24353fb6795901f1fda4062889c0bf2225489607f900a8edf1dbc106452b80da14ac10152239c4a48860d89110a43f0134128907d130a00a40e787bd01ed48768e091628a4b05a47e18eca80d701ac292521b85324344006812ea43341f43ae8fcca42f192c17041ad851606b290ad1e70f9a484e3c090be8f87139c3e152118ca646da813c601204d483e0338340a41b13547e1520b8a9e15b2904c6530ad933e602b8cf8a40f139c26f8daaa40b0f2c2d9518ba31642fa901c2d902890066014801901ed480621d8926a3ff1dec78391b6813b05ec04e51fd88aa15b28fdc54f1ee13e0614c8f80a19b43341e1507387ca41ca8c2c06d06793da63298f688c1318243058586a2fb09448be501982c646121c3c387097640628b9c44722e547e60b1906ea38308fc0f64435885a10d23c4c78902321c7c10640bd817a47028fbc451086907d614b81f4a3eb3db43fc51f3862a073c01751f1846e03d28f7c24d04f147b62aa84310e7d47ae2fc850ca3cf0e6c8f351e989720f1a8b2c00904250e961d29164a3cf153c2c451e587ca24aa8f1c3e5094a44144955153a0aa454a8f0c7c1077d46f61cd8b8a8f17017401b91bd00f91c36386878b0fb146f68678337225203fc8de45758f8215d27a1c14d022a09147a147c3863a1f0c2b951df82f63caa387c4a50e1d477608a8d14a3b70c2c3b390570e7d43860b58251130a00a487051d98a9e0e8439f51d78a9e0e843a151d587d60f9c74f46f7806e04547de83ed02b21bda8e9c25102d601248e8c0f7005226128bbc04d0321439e8738eb48ee3087c8bb443988721dc28e7c0371281473682a877a9da31f640fd81191da1466e2a9821f2335472e1c191c98c8e0a9a8e3c183086612428e2c52b0685470e0a6829922bd470605f81a2a37f05b423c51bd8fa63b6c3ec4ec59e1a03dc078828f1d8946ee0e784d28317062c2484f8987ae3e2283dc43b20f546e61e99011a0221c328dbc54f0ae146d6024816b04a2445c07b501d82be40727e0c4c51f8214728d9c7a90f6a1f628d8cd8f177146be3d987dd0c391e2e3c587b8a35b1df482550638166418a390c7211f3546ae3418590a35310b486f4eaf89ce3aba7d3c5531f4d069616281a4a34f00ec4a051a58aae16228d1c295043146863bd875d1d6a2f8a319c1610289019619b83330b0e019486f863309163a727cdc553043a3e6a788c54f1e21467e216815506c93c762578f1ca33b0f9418c4e1b82f61fe20cac02903d5064604681631e5602fc07b8191032a386a8b8c3b522e1466e32a8570a3333c340174efb82963bea8c9c42d2325465e2a981e10e3215ca8cac25105c1464e0a7845ea32304140618eca9d1b0e44746518f833a39ea8c6c42d212a462e86f87788feb42543fa8778a3131e0484a518782ce4616220847e8a4b14941015183829a0d928c0cf010e921bc28bfc0bf02be03c28bec0bf02c243828bdc1670882050a8a4c447229145e68248382a2ef0a64868513b872244ea80fc441203d07a625b8307037d079e0f481e69f87005c7e15175846e08ec0f94179849e07b20bbc179229205da8b9c1971cf600740a351718c2618540368342924b0e3c492857ca2df10b42138b38a2db184c1a14ff1838e3fc27e9c38f1fa545ae1d090ce92bf01744af5169a272412a8b3c39922cb10cc39f5029884e155c8145163822a) (ReplayFast.packedGroup 6 0x1fe44a7877d0dc21de41da808d0b8207046c789a10016109486f41c180da0ed42b3857f03820d0c087841d0b9e42920e0c9ff129e1df4370811501021e0c389817b03820a143bc8d8f0016437c3c087cd0a220ce42668c250a9e0e6c2c38609022a159c2bf8271091608c42b288f88b8301b41da830f0ace15fc046918518423c3401780510b82247c3fc48e9929e1e0c389811511d10f7e13f8c1b022a0ed42a78347230a27fc4a7898b0ef605240ac8f070ff2043c20e83df07b6308c1c4847f2362443a4ffc4af1849262e4a787830e2623a247fc4b5095e30ba474ce1b037917062e085d307b6141c88747538c021762246c4fd24d909fe0538c1b04fe12345ad80a715d20e6c053803b12822de2246c8e9180109c625781150736153c8f3858705f212343428271037a07043a98157061123a660d827f073600dc4a08c2684ff27c460d8065181a09fc600476f83b6075c7fa427f977200dc1cd83c30ef61d7418e84d709ca24ac3bc92450616153c1f4873f247e2f8c212877d0dc2045426a877b010645c4053827f0ad607b490e82370292055c0a58bf5023e2f3c3b7920311fd09fe08a854f0f021f34304877d0dc21dec0418f0722e214cc05385710c9618bc13f814902ae052c5fa915d023e2f3c3b788e884ff363c02d81150102458c4c5827e83770ab40dd49fb8a023dca4b3c0bf1e56058c7f387ee8f1346dc3e387810fb5019605280648d6746a43bc451b8cae0c1c35941c989aa46720c5c25105cd01964f880a513fe306c02e8c1f01920e8419880a700ca0e2c2d28f730a0207243c480350e0a282c61890950ef61de43be87670ee61b84893916b00fa01ec28d82070226062a3c4d0bd17d1072605383310b4a414a032c9ff1836019460f83a1061a07243c490bf0ef61de43cf8f070ece449c8b0860b0a3231045038c31248646a45ea896717f6058483790291871259e2a7815b0cb647fc230856d08c60884214842b0bd649020e4c9ff1836307c4fd8a010392259a500c3a1184630a40fa8bf493f727fc60d8c1f1ce613f44b3c0c913ee30a44fd896717c527fe0328c0092cf42fc3bc876722d61dec1d0830d20aa0f5c893851b0efa1b84754805d006a071c10e8f9b249e264c03d86cb0452081c089812d21191ec6026825123a11e2619880a720a51db620883e28af30e2c187816f0cea3c5c1ff8e730af20dcc23f441387163dca0e4c4fd20f902ee78b8e7309fa0d5a032c0a50176155c60f83a1061a306c85e80650ace104c3b6803700ba0c3484a81c90ef61de43be81c70eba004c3b386e1046a449c30591da8edb42f42d28c30882700dc0b7838f0cea24943ad875f0e7e1df4212913f0781019620980650aae0e84186876d212a1dec3bc877d1e0e1d0c370875d0ece449c3058557074224ac2288967236e08744ee90568edb2f949228c3280cb104c899844d006e0324495831d0eda30a42f590bd0aae00dc1d0830d043a42fc26b89df13ba264c3bd87810ef21df43a187cd0dc20f54032912907ea146c3c4476d925600dc18e85eb089a03241d0830d1e222fac5068a112226136c5eb84351f9e43da209c037217e48643bd40bb814a02ea0fac21f23fd02ee60f87b11f621db42ab83a101762fdc4f089e324ee425205dc0c917fa159c85e8557074202ec84a81c90ef61de43be821b1d521d743b3874d0dc2450c893860b03e902ee06483a1061a2f9450089ff0436104c5e880bb185e0ee40cb844722920a543f6924f09421c9c25287810781104e10d8557006e454205dc1c70aae00dc02e83a1061a45a482584e909b61dec3bc875d0e86004c3b391ed12560f548b585b9082602ea3b6c76d17c13ec63d88c1f183642f40e9855701920e845fe85671846072601b805d061a42543bd87790efa1d743b386e112560c74893912900fa0fac305811923b607248594bfd8aae0e845fe8bf713c2278c93b90be97fb155c1d0830d17fa42543bd87790efa3c1c3ae87430dc224ac228926b12cd2ff68e58c3292cf283450891da8f632fd41d08c1f183640445fe87b1062e032419880a7011a3ec41dc8be3179e086c14c89669f6311345e78557006e01741d0830d029a0a647d88be7038e086c8af4bfd889a03248eb8bfd17b6087478851d7889a155c01b80c907420c348e58beb141a284410d911317ae454614c924f0e4a1c9c3af8741125649c418e5113a03e47e414a91511875404685e90112047169461350118192113402e9113202230a2646c3b9009a05e40f78c8d039a408a808c037061a42fc8e5877b13c2278c5e3875d23ae24ac808831ca227013485f877b0efa1d743709112a397087c788496788760e3c1a988512396259a8afd24f0e4a1d7c3b486d112560c748b580b90bd6402a3d8c38f017e058c3d84fb188663ec48af501189ca135c21a4f118aae00dc1d0830d1e2242fc27284d70ef61e043bc8f071d521d748eb87cd0ece46dc8a1892b0c1245ac31783d52021307e0528c1e8f6311040a28ecb05fa1ec423f91e308f9062e1d0830d038e3f3c009842d046a062a93bc77b0ef21df43ae86e123b547fe25a865b23fe0efa93ac05d0fb649ce8478d8ea4e313a426d8434a4df42fc3bd875d1d6a2d1a8a8d24f22a2412a935c21f236d1dbe646926b0a86080a13fc27f0edd307e60f8c1aa4db01441c4832aa4d7)))) (q (q (ReplayFast.packedGroup 6 0x170406481150df6047429e8f3914860704515829911e2239c16088f48a7b02ac3438115006e14f41908a2312fa165c543453d8df6045401b8a43073a015c29e8cf90baf3fdc0bd86e28b83175c2e08feb11d2242c532832114a5242e782815f14fd23a62eb85c11fd609a411d826d047208dc093819f11d23c140b58a43155605fc14c893d043607ac54c48e98bae00dc11d8239046e2874532839d02fe133c0e086e914b21d7414c81eb063a24f4771893e8b8309a41368239008e012450e8a6514ae070452c821b0642067c529817f0b81175e11c823d0bae3fac0238a1d1d2e427c0bd813f0fe9175e25a80370726022c0a488e90fea10b43d083e5213e2874023816b23e228ac088890b0bae1dec3be87010dc20d8400391028baf12d42ea85d10b86175c87983c1146a0e6c7ee8a5092170de478f805522061b843be8f1291d308e411e815f143a3a5c0bd8189028e111c53347f5896a00dc5118a5320420b54023877b02221d748f291f08d0f26bc1ce8687138e437481089b10ef61de402387011d123fac3f5815f13651a1e11c823703823c144dc89b102ae1fd434389b68feb3c144d8803b038226e40ab823b046e01247f081f302ce13544d9831d02fe02d414c90d50eb51a1e122821b121625640b382991365170614c893c865b02ac2e08a3113760e7402b832d1c4a3a5c3758ab50dc23c146c78a5a865b08e411e817b02fe062453b832d156d17062e0839d0736165c52845c18156270451e826b04da02ac025808b061e3c7c039805520da0e4c2e08e25099e3fdc04c817b0d0e1b843be90210dc6059c541843b04563f7454346e3847208f453f832d15c11a1e025808b061e3c7c02a906d1b1e297c0af8a7a8b83012c045830f1e3e01543758e890dc21de46c79021159a05b452f453d873a374a266c5670baa170c11b81d3048a0884273850d12c113261c583470d0d122e05289f887bf08ec11e83111f210c860b38320865b111c0a34323808e048c07743218882456a0e0c1710cea45720c8c0f1051e03da05ec0bd00ca303205ec9f1017a06440368311183607042bf808d0642013c78f832d1e46253c3bc877d0dc20f7c2458323184e308c21688f91d662f8a245cf23129e1dec3cf8c2317ea10b432d897508c10e9629a856c865b0c44046806d0382306c0c880bd0642013c78f83b522e2159c2bf83ff1ce60e2421d90171342132424585b286431b8c48f8f23129e1dec3ae83211316300c3918c3086432f243918bd4817b06440e08c1b065a0c8405380bd0fe90c8605380bd0afe27fc4a787830e26013c03683b50622023405f802f1842143c1a18321074a058476283fb20561fe21d2c9ff129e1dec783879f07360e945f38c2f17f208848ff43a5874a13345fa44d184120202266c9350442496461843a597ca24d45ed4321862201b4027808d017e00bc78f83b522e2159c8f983a507f6100c19085d9083a112c087838309a2051a1d2c31100da013c04688e8817b15fc4ff894f0ef63c1c3bc804f07fe39cc05e896709aa3fd41d284cd0a7a2f9c1108bf88a7b153c4ba85c0899b2f1c1108bc4874b153c4ff894f0ef63c1c73984d50ada192c1c483ff0ef20c44046806d009e3c7c8b88f2509ea38e423f8149179e1704612432da2e2153c053832d15e226ac57c8afb0616137c825877b0ef21d741d28eb506322bac57683e522ee436457b432d873615fc05390bf0ef61e043ae86d300da0ed41ac832d067e013428884cd17ba301c87d82090a7913362b38037128243bc18e432d80da0ed4188808d06b2461461091988323306c0e08191068e3c5c19684cd0fe9262e1cd854f1c3610d23fac39b0a9e1fe40bd8bcf184610d60a787f4865b07040c8806d076a0d1c19f9185009e1fe4087841d07f614fc196419198360704053819115ea1b8c48f8c010736153c791894f0f021f34304877b0eba1de4064830b006e24ac21a831c923f065c3fc46e3980247e41cd80c90a9e0c2c01b83c30ef61e043bc875d0f9a24ac18e8609086b135c27289f7179e10d486f4191814e2bd40e08c1b217e06443718c0091f3002c86f46e391fe1e0c389877b0eba0324495924507ca2f8c3718bcf06220234036804d11d33c7c8b880bf1f061fe405f804d02f63db412780f701ea052480a4191a17e30043bd875d00da45c418880c9011a24ac92283e517c6013478f8191179e1b8e3bd875d006e0c7427284d712560c2c1cd854f0f021f34304877922ce437c50184348cd31b8c040432380da0ed44c28c210a1e0d0c1da91710622023420b8c8d1e361114191863d0706191c8ca463387fe39cc1c4816f0876405c4d0847f099219ca05ec04f00da0ed4188808d07fe39cc0b78ec50686143c05e45c19d0e0e9400790128acb02fc14f86328a4f056c92d44cd80da0ed41a3833f0a42149c188808d009e3c7c8b880bf005e074427e8c8c891710ec25e84770cd2462213fc009228102f67dc802f04de02f43fc41c180ca30340538af51772306c13f81c109163c8c474815902961fe40cb8bd0891713341cd854f091600cc08a9171094a309c4fc87f90786065c3bd877d179e3c1c04186e10296020406b820907ca42d45f144cd8672122e474814b07bf1fe40cb8bce867312e4138c5ad1859070660d89ff11d205646118c1b014e09fc1ef811f13fe) (q (ReplayFast.packedGroup 6 0x1e82038c071076647120e6c1cd03dd12b60a78c6482a3054425641ad83f206b2094c1f924ba0a2c2f0812897770db491c4739a41e0cf41d9850e8a97152c6e28dda8a97195c32a8e0282ab087c5f8415182a22ebc0aa8bba82a3054439c445988b6116445640e9990e373c2a58b5081bf03a406f4fa58fb6421c88a4f958ac60e0a7c8d24b217d127e744873f012e109424f4f5f8dde446a761c18924692ade0318ab71d853b4e1ff91be93c70e740bf89e1812e3a243bc902088732fc46e88bfb17e60e5c8e78aef014e154c4f189e109be0e5c1868b9f00c60f0c7698a830ef61de40938f070eba41543b3856d063211441ea84810bce18bc28984389e9f11b42034f3d8c821a4a4c6c55313193c7e18590289e230e6c84a4ee5884e4732771c299000a434276fc4b5210a4252769cb9f178e2fcc762c39d1d0b05fc1e1909b20b135a67728d6918d101e601a80789ca7139c2708e009c6f1c04754921a8e8b0a648e181c70e8a43423b5c22b0ed5132e6c482991a71074626581d08f87125421045738f3e3c1c2b945d3807a1f0a2dfc5d30b7e101270dc1051ba712640d1424182d60902646c30f20ba403a381c7030f49307e22390af203a066448b906898070e743f5902097fb36448104bf9a0b2426c7c045778cc615dc33790fe97d3156c1db8fca97cf1d748484aed87164182572c04f20760caa570c04f09992b36000894091d3437c4744ac980c62a0a55bd08721d12ad6925894e859b01741664aad9e8a0f82225c21d1f0d112622584491eed09061c982409557438c36f875d1f31069629d81db03492a660fc8ed2950f376c10e8bda8247098c13a8122936701144d9454ba1562fd43b491270a221d7c37083bd066201d454383531b8600dc871831d09aa14dc6ec85ad0a963f1c2d28ddb1d6a07b46c54a87877a017419880751b1e33cc5438dd51d2e427c0bd81891a9242bc2238dd6950f0e3463b8f1695073fdc84d904a94ff01141a4806701111bfe0c186fe93630e4c4d84a7b811e44ea53bc15f20d929a61868fce94cf02fc7f74a658886405a503c10f140d297e08e8ac888cb11ac2324a5b811e406a168c15705a101fe019807e81af00cc06b493ba2ea24ea52cc37d2091295e1fd8f7694a73a2448a44879d121d9c2434a51817e057c223817b0281290e1d38e890e7e002c7fb46ffa08a12bc0a581150dfd28f618691d8946b0d3c79647eb8ef61fac3bc4a3180961332515c4b500660454166476f8ef61df478380830dc203743b7807894470f0c8478fe4943b12d416a477f80ae1dfa166c397059928461ff804f123528360378fb4940f12547da4a01873a250400090c293973f1c07749c79de644523b5cda50ed6145c2a783a10b1127062fc8edf0a1926f65ff8063174126ee87784df09c62faa4dcc1591ff926de220816308f115962258564936744ac1a480670b8e2472485c90b224926c60b3804b012526be26a84708e170c1c0e143758abe0dd403390610e160f6c19e417782ee43224c5c447011e0c4488f49759d0608623f5c7011d121faa4b3d0a3134125861fd83e2802b00540388fb906552566742812e927f022c3cd893d9e9e0f8248fcf5508e124768958f9520c1245e0b28fde8cdb0e3c336491582fe41622b9cf3d0ae5242e0b780bf2462407a0d2c6ab0349187e2a0861f0c4e16fc481c2630a5d20262a28ebe8577182c26291b285630ac415d8809122a0abc48b480985820ad448e47f5809a09440f944ad97ee2ecc0a98bc6895312a472584a71c6d12a625484ad1c591e867298e2f0966390a085c10b026e03847d2477f812e48847f24729814a2fd2385d03b22550f861878389218104361f0810d018d188e2fa86228e071c1c3948f5e8df742e489345d780da0ed419f453da136411a27bc55b071e4302266c38b09ee0d1c195448b896a00ec86e83ed06b61e82196c05106590c8e1cb90dc8383012c196411d8916070408e432181161c2a11ec08b061e012c78f411d823a28f209fc049244d04764fc80ab0a7a3a241908323073a04744e380570bae389208ec32313f20c8409f853d01160e742e885c304be08ec136823d0df6057c0b2811d0cfe1c0c02a806300ae26f44d889cd13720c44017804b009226ec26689b68e073a2411c823d012e3fdc0bd8147084a111c4e58aad15ca299c2a9865b022a202439f46fb864629ea09fc13f14fe26cc8368a770df61fd229ec32113f20c8c36e87790b8214f48108a7f138e057c02b8d8f14c9170605589f888bf071c01c924c864327e4191832114f50c8e19189f902fe0e7422f80b50b8224dc381877e8e1700fc1ef45c19e7202ac4e3445f8156117c532909f1361117e0bf839d008e240c4e384b5029e10b42e0870b0f3a06f422f811107ca47c2481d09f159923d674486e38ef24252191c26904da049c0cf826b04be27e419186e314d23ce405589cc8dc7097c1368237047a011c0b680ef0156048a191c239046e0c8c0b882de864702ac1ce86e302fe097c1368239046e08f447a89b91c4a1ba4380890b1206052c1918a58921705240b6812f016a296247ac21f127923a63bc894e8dc70a645524687877a02c22e0ce891d0e1faa29eca7b027f09a41368239047a04fc83a915a838307044fc432d847608dc28081f28383122c055832d0d0e097c1368239046e) (ReplayFast.packedGroup 6 0xb644c7820f12f10a964d3899f132e1abc4798997054a267a4a2c1b712610a963f38757134e0a943578287141225e2152c2ab05860b1415689311352263c15281b31289038609c82fd01c12826175830893e710ec23e406980d20282067c0d3019e1ff240fcda71a7a368c4f18c7a901b203440781db103d279e1e585c78a8e0d42269c38b15c90fe61fc84011ec510fe7018e531b310f7e01e8553043a3bda1bfce73128e3c6a1b9c38920c20fdc1fe912b00ce0d24022837306fe10fc19383df0b8e176219fc3f71c7245e2193c6150c260cea00fc389087a10fc7bb832707fa0dcc1be8e390a42134c00f833e93c314a48dd49cd9c720fdc7a289a084c3099413081a68493034c124490b809e0e241ff890a937f41745f449ab82d63f7a4cac553043a15ba338c0372279122624486658cca19c43a7498d86c615b238bc0370e2d1e2e1ce87671246015c7448099006e476c495831d0b021e2a4b8c04702be3faa4b7c16520d9254e1c88092920b0e744f047618ec21d7c75c877d11b743c422e47e9888e05023b7c1150066288a096c039016a04b2395c4a7084e236a394c22b043a40ca224c4490c4b37440748b5101562fd2224c0ad17e90e7e0538b508447019c1a5808881d3254c0748dd90c4a37541118dc317ea0e34045830f1e261df43708729190e015c84f8a8320a2363c6a48dd71b1633cc1d88c1e81d3088c6e18bf5009601d40748ddb099a1caa074c9051b1600d43128dd5096a03a46798115073e0b346e7439f81d233cc08a86251baa05644828d8b006a12d45fa82231b860d1c396879b0bfe0f9420483db12ba25a46ee8c87129e015c3b740e98446370c0748347073e0e741cd8c870fd237721cfc6251baa12d41e282231b862fd407483470e5a18946ea8aa9154a1de474480a5190e015c84f80971a9205ec22490ae81d318946ea84b517ea01d46e780e9072e0f043bd839f0ef124163128dd5096a088c6e18bf5071a01d427e8471120a373c074839700ba0f043bd87790efa1b846c78cf312de376c1cfc30d20aa154c1cf842d1bae434c6a4496fa0be3f82312cbf50c4a2fd41118dc3073a015c1e1877d0dc242b46c78cf292a72fd403a872b814a03a2111cbf5044618960528c868447015c1ce803700ea0ef45538aa3144626541e182890ef61de43ae8e89063a025c04c80fd05ee07e439e871f0e56088c2738f991bb616946ec422389aa0c5c6c5820d0a66137c29d81ed06b2088c3128970929b02fc0af804717cd252e82c909b0fb525263ad875f124e1df42528f80928f0304026816f04a20fe407b47779ea60efa392c3bb08d1040e08181208dfb0d3c24646d18aa6087c7a4446988de11a423a8f4c88cb0ff423245f7870a0d3419542f38716013c1798a651919175611782ed1d2217422e9c5e107a61ea22e8c5e9058a091a20fc5f522450b6e2fb829104b1046e07f811a82770f6c20f40e185b64192063c3dd01c204ec06345cb9fc20e442808fbb214611d42be45b387ca26ba196c39d07362eb2136c46d080909ae2ab83a10eed09a610489648477153c1d4877683c3087c0e384e70aa63ad42e98eb10ec60ae44c6412d843a071c7c7812d0da21ba4392809702564342039c073027e16ac0f0823b043a283a11dc13f0b5616bc134823b1b5509a609f85af04be170c2d886210b42172c2d585d5079e08ec2838952847717542e1823b046e07ac0f680510a090786056813e80e7078456e8073014e09b408e826b14be16942e58ac704d20cb42e8835512de16ca2e8c26d04d6297c03980a704d20cb40f085a50b96161603683b5229d09a6135826d023a297c2d485a504d217440f08695158e172c03980a7137e2b7454a8209129625342c289468b6709b408e8abd0b562afa136c26b00e62b7405280bc84d702a4039423d8a6e1bf2039c13f015e01ca09fc11d158501ce08e807313e604fc11e8051244d08f62d58073141e16bc56a807315ba153c11e8f7113cd08f603989aa827f16bc12f81e10b96170c2d886210b561754283807314120f3c4a940738baa170c135826d027e012c11e8073244e16cc2d783450e5a16ac28345b3827e012c913811d152a047451c813f15ba0ea411e8055207d04fe08e8add0b6616942d7813f14722acc52f8a950a9e139c2b787bf1d7a3e1a2d9c5b3015a2aca2d9c5d50b8616cc0e98eef04be16cc2e18fb50c4207842e58ad509c625222d9cfb503c216cc2d5813f152926fe4df85ab139916ce05685b29f6b2b742d885a9137e2b1c8fd8a5e9d33015c11590c2891f12ac2474add83c22b7234bc517114907862cb81e10b42297a0f0cfb50d2e166c2d0811d137e2b1c2a98f711566012c913823d00aa2b1c54a80350412138474c81e09f6b02ac34b4e839d06440234bc5a1023a27ca2e7c5532131126e24d8301021e1a5c2e78422953300dc02b839d0786430c51189950ef207e41448e891532025c38d8fb385ee03f476b412d9d52071c82a8013025a4342646c4ff19193ec602b8f8c9e83053c5e2821d17ad3bbe7d9850c9a9f41b412081248b93172420447878fbe1872276c7e30fbe1ebc3c384ed0b6e0fca511c39d14450e061c08d4e9b8b0f4426148179dde2ee2244c36906f615f2179c38b065d0a6e179829a85f7122417d868a902b205440b802e8f430e2c7a044a98952))) (q (q (ReplayFast.packedGroup 6 0x3b62430c315062221820aac15518112a9e1878df8954b0c54187802d00360494282825303d52a8e077840a952b494c0eb81d910ed2a2e2a3854513312a2654488d50d4e22fa544c6ad0d422302538c6ad0d5e23424dec9bd11a21abc45f426d8bf609b2537c8d30d422342536c0a31132225c34e86a9113641dc44849bd8d561ab445e48cf900e1aac3ff48618b1a14b2420c8450d42211a20dc49308351e2e30886390e9d174613e85d08c430f3c1a842cf90d2218215ec78b0c4215ec18885a5062a165c29688cf01460c3c2858a391082371c15e89bd059e213c355885a859f0c5418982cf110e226416086a510f629b446a42cf862a0c4c16782c90d3a21bc43f889b14db180476a49bd937a2162420ca6d108214e44de4a39947221124dec8d10592225a420c30f0622370428b8dca8f1718842bd83110b4a0c542cb852d01462874285c315061e00b400d90cb0be6142a310c5a5119e0c4418a85970a5a18843c588c30b560c3c016801b062221040f7885703b222945ee80ab06a91886187802d00360c446e38e111bce251431081ef1092086c6d5478b8b4a26f42d58597119e1e2c0168a53803607ba4dec5ab061e0c440558355114614dc41b478b861e26f442a878b17e126f618783110a6e26f40538355106d2826016801b0fa207aa310ce110456325a2e1c25f0b861882467c5a501460c3c5048ab9119e165c55d48cf861e0c4455886110c1e184c28b88cb119e1a9444a4a098b4a28245294a1d943a23324dec30f06222ffc60589bd1741294e1bd836900e619942be830f062a142c2f986010622165c29685ab06a2294a536c85910ae14e441849bd937a155c11585170741297e1878c0694a7214441b88a710e2229429c81d71b5528262d280730cca16ac016801b2196282251cc8350d56210a50ec8cb0d562252504c311061e28241a888a894130c441878a0906a2229a504c0a3061e0c4435583511115266644588a70d5622a23c5c21b17b912de25b84b91bdd1c6e43a86a710f91bde1cb895f07851a5e3808ea92491028e61680a3015a26640528369003602ac5b980930dee1a5c6ef46f792b605ac0b286f71a2d1a5e05680a30d2e38fc18880ab061e087c38d46978622028c0568e1d062a0c3c05585a50b2e38f41aa852d0d2e390237bc6f71af23ce465d430588de039c20340a3861e006c3c58feb015602940518b67193a0c146858f39022a35747468e0700662872182cf0502be28e2051c0a501560c441828ca3162e00dc02e80a30eca1d7c372877d1b1e43cc6308f0519750c160558311073a0c145b6803701461dfe3ad87650ebe3a24372877d0efd0c161ce878b0156006c7f58305014600dc01d8b2b1e0a057c5c38b410fd643ca182c06315060de41b8875b0eca1d7c4a48e890dca1df45c690591f0206c489440a38f1602ac18883bd0ace0c54187831d063617ac2cb85a5014614b41aa8ddf10a2222c41b88a5060a07640fd84c50a6e1c723c5c369061e0c440528a091fbe02ac3c58deb16ce3274529816702da357479c8d0a94a72d9c64e8e0714be43cc0af877d1a16283e370923a8f17283c6ef836914123f7c0a480ab014a0c445298a95091629c4810877b0ef21df43cf875d0dc22a240af8d351a262cac5368a6f0f152a26810877d0dc21dec3ae879f0ef20e743f58d871ac22d045448a8b0f1724d43c54a71896a05246658ca318c23d94879815f0ef631d43cf90da94a70da450480ab1fbe0294016801b0622059c0b68a5319462c5c630805d022a3df47c64a53862200b400d8a5316da2d04595891500761ba43ae8a7094a70c44016801b1efa00dc7d8831d022a1d6c66f8a531a252a561888379005a006c1b88e2319762e1c0318037150639844a48a719f9a07ba507c36914123f7c0a480ab014a0c3c4d58e9b122e297c5078cbb170e34a479c8d78941f122c66f8c0318c128260528369061e006c0558a0f12b6024c0a4816b02ca297c5048a71091639ac10e8db894e334d410e8cee94bf2d9c64e8a399c0e427c6ae4a0f9bbe282410d821f1b7d282618883bd01560c3c38dc35310a10af615e82af0566216a15ec84f057a226215ac71b109e0ad4437471b855e0ab442540a3823a006c188895b04823fac0a481650e36122426a80a31c46122c68940a3872e0f0c89e8037007634a45958cdf01461fac630471b95822b8c1918a70841b3ecc38d820c935319cc23f49a78c06102a4cfc311061e0d424ccc30f1bf90afe409887f057e22624cbc3b9011a11147ca498f843a465a4c4c209155525e6033922e92e71de4744895d845643b2435cbcd176e054c60e47e3805641323efc47701da11f227cc4f9184d1ebe629916118bd119e233847320991ade1a3895c87430e8473f465d8c7217c435b86788b6b07642b585e50a7618643f187df0f5e1e9c27585b50cb921a643586ab10d125160548064926332ac0538b7888d732b40538b7a864b01cc19285ff13ce1014235904e92031774354861a858f17a40eb824720823e7a09cc13905510a964b98901134e0a944c489790fce1d5c4cb899f0d5e0a1c16389450d92377c0db893105ae263c1748308928b25544a242c785920b1c4d48955126124064cf8901132d25e64cb899f12f224060dc890092f3265c143899f0d5e442c4cc8fa112e60a1c30d85dd1352) (ReplayFast.packedGroup 6 0x97c17a84d50a9611b40f980a304a626f42378605062a0c4c35586a510f6235476a8887055a0b841878d8903b621122a5c0a304a6097c23681f308e610d430882f5062a0c4c03986730a961abc43c85e303b60fca2f1c30f060e36222a5c073014610d430886390e9e176c43a88bd10ca20f40ed853b035910d621a88c10d4a22f221ac6af0d4e234a1f9c83d0d5e210a12fc25303e611b415e80a307e611cc21a825f0cba20f4353884684bf183c0f98315062619cc12f8ea0886b0fcc23681f308e60bd426a8253057a028c1878435152a2a3a21ac5f10c1e0c5418783130ce61d3c32e863f0e36076c6c482ad11061a9c44443f385ea0fcc43d88a9108a07cc0ed84350a9236aa21ac37906d214cc7a384ed08ed0fce17a825303e611b415e80a3061e1ab41f98df90caa152c21a88748a970af41878df905ea15ac26cc4ed10a110d618781db1b1205c45ee43f385ea179412980a30d5a07cc226846d057a0c3c6fc864d106620f4420822f08de106c41c883b0c1a0f4c1f987850f1a1b6c36c84d90ba10bd612981f308da0af4051854b05ea28e421a88c70d5a22e427688a28a970c5418784730a9647ac45c86af1189152e18a83130c1e10d445c86a71562232217ac25303e6113423680a305ea231c43b86ad0d4217a445c88c908de106c45788b307a60fcc3c68a950db21742276c30f0622152421fc3cb06a10bd61298285057a028c1878125086a14cc6fc82f511a221e432a8869058e216217ac0a3061e0af409282530a661aac43d8ee910b5094e15e80a3062a0c3c12982f50a1a04942fc8a8a85eb20d4449843f11320af41878df900e6094c0f9846d062a0c4c17a84ed0ce62a5454842f588da07cc21f889908ea22342f584731122094c226854b10de076c2f188970a760bd22f1c30f04a610fc44c846d03e611cc448854b10de076c6c482bd0be219e431f82b510fd152e15e80a30bfa3d5c33c88970c721a8c44d443f857a0c3c21f4253805a094c52944ed85ba152c44c443f8a9637e217ac4ed0c69094e0f9846d057a028c18a830f04a60bd423985f90cf22244282863911361a8c2a2889685eb0af40518899061e37e432a8dc284a711b415e80a3062a0c3c17a914d04a62a2c28242f585ba45320f9c46d057a00b400d81f305ea226433e82dd03d60bd444c82bd0cfa213c16e886f061e2704600889302ca077412342f5857a028c18782f50bc60494449843f0ca637e22f1c0a3057a0c3c3258df90a962a2c449454b8ad6213a17ac0a30c9600b400d82f50a962a2c0f7454b81460af4187864b1bf2194c44b869d1136380443088950a7228e217ac64b1f8e2824051802d00362a2c0f841f388da0bd40f9441b86260c4420d42f58a96178c15e843501460c3c6fc86531b3217b417a856b152a20fa2f6c30f1b320af421a88311f8e2a522f1c0a30d560af418788591bf2194c10e8d988a970c3c05182bd0a96192c016801b03de2a2c5524247861e178a0f9c5ed08da0af433e802d05ba0aac0f980a3061e006c0f589c1048e30040b2871f005a006c0f5830f106620fc0ee87f71b391c7e1878a950bc7366469c80ab015a02945a28d95213e31e2123c859109620c442a82870bc62a5429d82470e6a212438f8f9e8bdb07cc2f646bb90b6028c46886a511aa0c54016801b062607bc0f586011daa221c30bc20f059d17b60518a711b8a22fa2b4c315061e075c0ec887b118e180428644b78bea101221ac315061e10d20f9c1f3005a006c86541f388da0af418a830f05ea07cc21ac5f30a190bd61878f5705b605ac60041f383e6231c42d846d057a028c187887b058207746ce87f71b1107ce23682bd01460c3c016801b062619f42f886770c7e0b7425b86bb03e6185c17a8877117221543618c01107e20140b581d7081a338c06888ae85eb0b74016801b0be21aec0f9830f06220bd443a884b0d8637e460085690ffa20cc0b28a951a720f446c98d991b2a06bc1cb843485eb0b74016801b0be21aec0f982ab061e09f42f68aa70fee21344188a951b32091c2a9872f0ae21d1c3e282f51d72436a3fbc30f062230040ee81651b2634e46cc842d1ed21e740528e89122a31e235dc315061e453428646178be20af433b863908da19f416e887d10ba00b430b80a3061e006c35887f71bf21e7c865884724aa075c0b28d3921b6366225bc5f1057a19dc016863901460c3c00d86a710ba37e48659255015a12da236c2bd0146204c23686bb1042203435686a7104620942f886390ced203635d8821101a3f1c407480d903a1aec410846d057a006c015823f101a1fec0778ab3104619f42f886770c7e0b7a559c23f0d7620842368813057a028c18a830f0626192c350854b104a0b8c6fc8ed50ca617d468080d11031203635d882108da0af4051830f005a006c3619123104617cc6fc865303e220346cc46bb88da204c05186af1b8a2072236c81301460de418a830f062600841b8802b155611b441086af0d4a207441286110d7618e403980a10282202c339874f1cfa17f4408880f055a351c0bf8c8488db204c55582bd01460c54189860f08da20743538825156301cc339865c88db204c55586c30ff611b440c802b003603c41878fc7101e034467f4aab81460de41b4830f00360c4c015882308fe1aac410841f1f8e17d45514aa98932)) (q (ReplayFast.packedGroup 6 0x138c4468325112508c608080cd112e181c051826f11360c541898ed5208615fc2c682cf143a0bdc0ff873d04ba1edc3cb90c70fa6224c2ff888c83430334137889b0146225c35488910926223c24c88270202120c069886f0506181c117830f01f60c1444687d30f1e1e443cc85330ba625ac4308515143903ee14a80cd104e028c44b86a91122034c43782830bd207cc40982e305361d2c39983d1189209246e8803d22ad034e13780cd113618440518315062608dc7e388970bba1aa444880d310260a443a78ed50c5221fc15f83cb111e03ec2418499104e0a6c08081a90e961ffc3c982eb0fa6223207dc0cd06260c54137889b05223b5443f82311f8e225c2ee80a30d52224406982dd0c0e102c4138a6d0602097c0d0857f0b1a068c3ff8095059e287407d828d05e207fc116440b819a3f1c44b85dd01461aa444880d310260de41b481a90ffe0f44175847f097d0f2e189826f019a226c7e388970bba028c354889101a6204c1888493093639dc41381a90ffd0a460668fc7112e177405186a91122034c1bc83690c0611fc20540d3819a028c137889b061e0c4415e888d13320f2c20d888f083e16f430080d31126209c0808351019a225c051826f113614cc51c828b0c3a1e3c3ee84830f660a44349441f912e266420d888f0c0e08dc308831506261d3c76a862910fe08c421a85331516150c4498a39143a131414585d30f0d0af6187831301da11bc15e44058526222c2a4862685ff21bc00d802b0ffe0bfc44680f508ae034468c42ff8356222a137c26f019a028c17f869d112d0bfe066889885d70c3c18987d685b7034467242c79142075c44e426f8d060334051846d047b13b444540cd8146033434186a108da0b6c27688a8819b028c06688d5047a234413788c7058e14cc29a886114390b1e06688d5014608f4468828704de231c2ef82c7235e0a42163c0cd11aa028c11e89bd11a20a1c13788c7083622dc2ef860720ee410c417888705da08c408081f70e750a462bf858d059e28740ff87d484df08f40518999047a028c4de830f0622279a11ec2d70479075e187801b062600ac20f85f50c46075c1488aa2847b033411e8549115108f606688d504de23343e8887b118e00b400d884503e208f2137c54110c106ae2a48f46819b03340d5826f058e101417584ed11550bae20d8aa920ee034c31484ed05ae15fc41b889d1146227c440858d0bce0f4c11882bb11490b1e05186ad058d09be06681ab01461ab413782c795120bac16382d711710bae2a488a0858f135441e802d00361f4443081f110ea08f445d426f819a06ac13782d7059213b417585330a820bfc433883f050a0b1c7e3887685ff17942b582fe880b0c3c18985f503ae2aac20242ff906e218c452828503f20764262871c85d7033413781ab05ae13b476087d105d60b24455883710c621c44308285058e14dc45242eb905606bc40242d78a8a142a137c0cd09b206aa0ebc30f062611bc25b41ab81461aac41089bd05b60bac416826f035622143228ed905fe124c34a82cf116a16340808a1d03fe216416d86ab0fda0b5c43c827d0baa075c51c41ab81461aac0d580a283ef07dc0518315062214c450e81ff059d09be05183150622182c3068a1d116a1634298849304de1a62175c0a305b626f43558aa9110a06ae167820f10b1033605186ab019a0bac0d581b5100d06ae0a480a305d626f416d82dd0d56097c0d5882c85d7052400d802b05d6107c7e380f685d7052400d802b1395097e1808e1a81a70c0483840cd819a097c05186ab09960bac069887885d7052405189bd05b60b74355830f06260c440da82ea84bf052405189bd05b60b741bc836908fe097c40b4435861e0c4421f40cd819a3f1c0a4843509960b2c05186ad061e0c442a585c308b233d469182e308b610fc30781f301460c541898a891daa17cc45c84df0912349222dcec1036a200222cc45908b613b444e454b819a052421a84cb0a96116c2a4889c8a97052421a8d18819b03347e380a3137a034c205c999080f0f2c26142bd8c061032069c14906f20da41878313057903360a480a30d560de41b4830f06260c44069847d08fe10d416d887905ba0334175c8cf1dea22d420585ff118a0b3c51c82eb0c1a09f411781db03f217443978ed701f6040441683011ba5034e05186ad080e132c2a5887501a622b22a5c4ed113a034c43844078d560c3c43c80d3080e22c2067c0cf10e6033440144cb861e101a236ca891136226434f8890886b0de41b4830f062611fc2fa840a85eb10d43e542dd86f200ac0a28aa902810b6e53786ab0d4a235215ec9a708fd097e1b4801b012507ce0f9814906d20c3c00d8093180107ce12f81f32299094e18a830f226107ce12f802d003607cc30081ee83e70af405182db08da07cc12982dd04be0c5418986bb0d5629bc42c8ed50c2e221216dc25f057a00b400d8f79062a0c3c2f985450a09097e0f9846d04be0bd47ab816f05b50bd612f825303e611b415e80a3061e006c17a86ab0d4a0b7446a885b1802256c0b387ed110e21142b484ca85bb028c23982dd0bc50bd612f825303e611b415e80a30a960bd423985e38bfa3b9c21a454b861e05c460042f581460af41878df911a219546c4821d10b1097e15e830f05ea097c2a58df90bc623442b588588bc7) (ReplayFast.packedGroup 6 0x2fc8268a671e560e440238a5b08fa027c24b82611fae069a016c441223900861cb80f10fb500561d58385068a0cf400a833a80370c4418780210036152431040278e0a384a00dc1050042009c0f982e301de215c013830f1bf200b400d80a3025103be010830f062203bc1e785c681df00841e780ef004e0c3c188811b06aa02ac52f412983de009c187821f025208746c4412986d2006c013830f1802024c4ad8165043a091a08dc0270b5a07ca077c51101de0b3a051c0210a8e028a082c021004e0b740f940fb814e324a07bc3971f0203c68438336819b38a46618e6d159238ea013c30f062200841e78351004e16b406640e1806e288a069cc8b02d6316a067c97f1e3e1de2051c30f0209021e7318e210a2e39a2015c1151a3d009e01383cf0041009e325837906d20c3c016801b004e0dc401583110042034c06780e101460bd417f854905ae06ac078807306aa1f440f8808701f604e407a81290aee19946c68dd1034a3382078c2390c7e06b2077c2e90a7614dc46540e180420c3c18885ad06a1034659e8b8318062c4a067c02101a6033c068802b0342006c13680f106d2024c2fe823706f20c5401683130d8a13b407780a301c207bc12d825905b2099c0a28673102d03be18a830f06e9033e06780d188e61b1426140cf80420684187801b00560c4407b80ef019e18fc7a78819101e204c3fd85ef037209f414080d10e6e1b5c0d98075035e046c40587c31035033e187802b003603bc7a780cf01ee18fc2de82df229a0c140eb40f780e60084187831106a6034c0d686c50146038407b81b700420de41b4801b004e0dc4015808701de076c2bd809302720b7c8a680fb02a22a342bb41db8056006c010808701de034c0d686c50146038407b9109019e0b7c74781d7805a006c0f8813901f6338207bc1b701ee028c11c831506260aa415382730cc103de11c81ad036e034c3258369062a006c189802b01c2024c8a682a9054e09cc3a786730bf617e407b80fb10d62f940d28bb0836f1b141bc802b028205ec25281b70b76184c069837b06e20c442c8914d060a03ec5508a93152e2fe40328a28836f0de48ad83150626076c1bc87e2835b183c2f8874e82730ad443f832510d9034e09c85330c2218e4069802100e61ae42a385490e9e028c07d85db036e0a1c3f681ad0516094a0d6c1d7056a217c0d68884851712e46e84287836e184431c80d3004204e42a380fb0d72028c8a685490a660aac12984b91b45094e4298875107a3b8445e41b78c221ae403983150626076c308863901a6008409c854701f6453435c81b7003619f43f6847312a60ac45ed41d787e620d20dcc2c3055a20420dbc5a5027106ce188830f06a506861878311034106961f68fbd09661d8209cc99f004104a66d5831101562fac5ef8bb117c20e5c8d34105824a094c8a640e582ca3faa070c82510421a9440940d3862a0c4c1ad402181a6228444580e5114e1abc05180e10d7222a444588a7050e1abc016801b004200ac0db81b3102a20a418089010fce1d5c15988810c8a04e2070c88b1142039445386af01460a1c016801b004200ac36481b7036606e440a882910022554070887105ee04a444040e59116069445586a7020a028c15586c111520b1407241a580e61af417d80cc820b1a9c05186c1115206943f987a70c5600b400d80210056197c44e81b7036606e440a882910020a4c0828f02834b3dbc1468483090a20a415c889e81cb21c4016801b004200ac0db81b9102a039440041298fce1d5c3e740d3906e075c453828b0252069445480d30bba1a6c35f888b11560bbc30d87e70eae0c241648850834b01cc36285f901461e2c45586a5111504a60eb88a7114604a40d2826d11510696145802d0036008401580d30d361afc30c888b11561f9c0d282ef0eae21c418482bd05962052094c1d7114e228c09488a901a61a6c44585b510a104a60eb88a7113a228c29d80730d8a028c44586a511561e2c43185fd05d604a20edc6730985075e252802d003600ac36381d705ae3f1c16380d3114621c40f888a903b61b0c07a82db10010dd62bd85470a090d6e11b85fd0bb10c96160884c85ef0bdc479861b0bc221ca182c315061e15ec28642ff8c1e184417a42fb8be21e2a136c30f062609b217bc0e70bf60c3c189847508190bc676787d285d7076c43842e9918a14e446142e3862a0c3c18885430a5a16741a842dd861e0c442d185a706a10b3e4218535107d0afe5c18b8916c63eb459342b986260c440878422819b0334069889885670ba4159830883970df40e5428185021fc2135c30d04d507060e085ca85370e4c2be429180ce1ce2146c69f05f50a0e023917e81a7192c069426f86b6415a12fc3b10c65097610f90188493179c8fb423d86da0dd2118c36d14b108be0ac848a83ef00cc77841e9806a3d0a0eec15b03d10686043835281f72a5441f883303ba20c2069c0cd01f60684448840501a60de41b4888b035611dc17f41a181f6033411e40fb819a03ec05188970d523bfc44840fb819a028c44b86a91122034c43782830bd208bc137889b0906124c24c888f104e0404118887f0c620ae407d81a10ffe26640fb87d3111a11bc20341f7819a225c141860704de226c30881f306f20c4c01387910f321e5c398896b0fca31243f881f70c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8408c8113224e01f43058205044e10348c6830d027206b2206c60b1d52101609c81ae844f0294661407b844e0d4c03d8405168e2dec5ad840d12de12d41cb811b0442196c0ad91111dbe1dec1f289af0ae50cae32d804b071a1e6c19583e509aa1e8c293440d80c6278c59a440ba45a40d449a440580c643cc74b909f15061df40bd86e11b1e06a41f382870352018c879877d0dc2363c74b877b213e0e5c18684050816166c676440b82f6101e857842520a910162cd8d4487e7338c69c90b11b3506a687987791d123a2c3b3912703fe182c1cb90cf0efa1b843bd879f1d2e06140c38063150612d4186803521c63f9409c82070352401a1f3cceb1a8642c46dd43d79a0e35648588e0a80f70d4c03d83d5814a2c2a1e8c65b1e5d0cce305860d066501ee18683bd00ba43cc3bd87790efa3aa43b386e1224e182c1c183cb006a01f403d8207040a044c1e88065054e28ec0d643d1814a28ec0d742c982be02fc53382c88797029463d43a18f360f948c94383814a32b21a9c3531b4e2dd472387db06a3018c5418035072e0c343bc877d1d121d9c09c86e11d16017c4b19127219e438c30581ff040e1c443dd8799082a16dc1eb8a3d0a390c1603187790efa3a243708ff7122a41646c78e5f1aea05ec8588d24857702945864227872e089c25a832321e61dec3bc875d1d121d9c15d809500c62a0c60189051d16017c240911502f6061c0ff860b06220d4475a8b2701a242c45c442bb844e0c142cd82ba86f7029458942bba1e61dec3ae8eb5077a0aec1bacb1300ca2e5215dd0f30ef61d7401e831b07ce0e5c19f84db09d23ad43be86e10ef21d9c19184b5077a01741669127219e01f40888113040a0dd421382bb1e3e332215dc30d00ca2b9c15d83798ab21d0a1bac60b07ca0c343e987950f6e14740328a4d18ba47541418555210631c2182d0f30efa1b843bc87670ef61d7425a83050afe0dc40528b0486e3017401b82cd224e01f4768831c860b43cc3be86e10ef21d9c3bd875d064612d41cb830d077a0c140328dbd169a2a7454f9264844f0d4c0318a831b4e089c3ed43699df206c47d8435ba0b2402c4e341db80c642fc3bc90c31d12076c82c4353814a329a1a8cb1b169642c45964311861a00dc166892b0272400447d4305861a320c5828c81189a0a9c01b82cd1256318c12ec1110609089e3bd830f0eba3ad45c14225844e02ac81140b7838e08940098711016e4202113c311044e169412e85971885097687987791d120ef403290471751089e2cb85a51b56089c12e8b78844f0e5c84a80a51956395c5bc8ad315ae089a17fc14907ca0bfa19fd0f3007a44e212ec0a5096a0e5c186805d21e600d4166877b0ef21df408a811902261e7c74487670dc2449c867807d0c16081419d906d0292034c4b18a830272401a069c149198a316c069897118de10b412e85a9198d0cee64b8d05213e25c46ab4337964a300c4b88b3a864b31e46718c0312e234e218acb0112e22c0a189c0ab18450c462d28e44861f00dc02e83970ef61de43be875d0ece1b84495831d219e44a46c784e924490c2658690a918ad0c161f28282860335144b88cec85ff192c76f42fb822a0b3217bc15b09590bd60ad814f165d0bc602e82cd224e01f408c84c503f61c72159c06305650bbe1c48fbb0a020fdc851857d0cc60542175c0c112c10ba634684c3124d006e00d89968207006c08142e38036307a06fc01b01bd0b7600d8ff285b7006c27b41e78036079a16bc01b1fa50b3e00d863c8597006c86042c98036296a163c01b1d590b0e00d8ea4857b006c1c1402f803600ba15cc5531f363cec74042b59c6e1ba2159c22b0aae0e82158c21b1f0d0ab677e8fbe854f1acc85f42938722059c0628fe2851b0ff427d847085173c5c2cd8356839341f40e487b085130a1c2a9821f00c60e5c18687db21861dec3bc82251e0e41543b3856f0ae23aec240911509ae13943ea86511f110a1e823909b217d0a061cb90e684fb00f489e426d87861dec78386d084c3195c2598bfc84bb42dc32b84b31b21096692390d084a7192415342478022467a11cc01b1e4a0e241dd808d06560ca427a872508ca0cfa11bc6551dd61f6a11ac05d08761d4425e8fa302f6104404b8ef3219d08ce1c88ed28453086c0d04227872e0c343bd87790efa1d7474487670dc23a2c893826f0b021cfa106c21b08bd07ce1ab893e83e30d5c3cd41db8df607fc4c98a230512083207fc397061a1f6c37d913d219a264c3bd87790efa131427287d920aa1d9c37087b50f720f5486791290f521e5c07f926880d3066c03441d78b3e130a0dcc553036f087c2b741b388763d2a0d7c1c7043a154c4838f9a835b3aa4783821d1fe2493c53486d1045218dc8c041ab872e0c3493341a7872e1f6c89e90cd0df61de43be85eb098a07ec3b386e109d63f048b591290f5a03fc17841a58cb615c479a91e0834308ac7418f8681fb015c1ce87790efa3a243708099012e438c7f28227044a03f4384415183de07b40e786030bb104e611982350d9503ee07d8b5a825331e46c990471b3d046e0748b50820b15747e585be81df17fc7ae40dd8ca603741f280ef0ae20d741b183c501e33d4422e40ef8f8a1f1c75c878111b5037623884d50aea47a206cc14d04b9028e06e800301b1027e00d81630882) (q (ReplayFast.packedGroup 6 0x74c1b840d380fa0194069833b0b4a30c462182b517510cee6238c3317560ad629e90f281a7034c1c68485056a0cec6618063180636040558fdf171e057c87992731a5d0cee1de8501015641aa15ac4b5072e13f451a85a508e20f9484a877b0ef21df43cf8e890dc2464c1399047146a2c4c02e8d8f1ec23172139c397212a1df43708b951992361402e8d8f120a2a0c699817b216239c2069c3bd04e60cec15a80cd096a074c7f0833708e62b2464b832301a50ad62d282b5090e382c5648c98890f0e5c186832321e61de47448767090e018c601890515063a2c2408d7d02f634ac2c0902f215d121e87987791e3e32fa19dc2730676169465a8ac91cb90cee72f8ac9196d09ce139833b0912121c19bc0ab16c22c441918336891738446628323180634c40af8d8289131694243c0ab08fb12d45898b6317f20c8c0bd80d121622c9a15ac2b519910cee139847d01562e02139c48303a6017424284b521e609cc3be86e11b1e0cfc2d2833a867f0cfc64c44859c8a11f62d28e46882713e42094475806e45a2239c2731c1111b64c1900880cb02941de80651855117e2ab908287d7196c4c683d087ab2cfc48b8b5885e30e4c1c68e0284ef1e7c7f08149210610b42a684610c960a6a139cf810efa1b843bc87670ef61d7401b83d712560c741f582f0833f09dc139819f1e4d01f603d807d184d0f2e248854d235501f62cd807c86b72a0c61243518dfe2efa0d8c4af08ba3f940d8811306b50d3e0538ba28467087455a412d82f608ca03ec07d00f604b2119cbc51e562ec2096c287185501f603d807c81f712e42578c3e80fb0ef46158065174501ee03d823301f601f40318a830b36393203ec07d01f611cc05583d50b3604b2146c11518a904b602e8e4d08be0ef403a8d8f06ae3c5c68e40fb80fa047407d834f08fa11b4025895b00c60e5c18683bd08920d4405590ad011610ec23a89c3163e0a340968aad07962cd21a8c2210722022c16585630a9a0edc16d843b072e0ef403a8351046a08dc23a911115be0a3425286791e9911b6236839706a208d48f48dfc88fb166c6d543cb87ee0a4a1a7c07d0706022c16d811d1bf242b404582db0796395207dc07d023a11f407d80a5069d11f61de807508e6166c23ac35715b224fa239c0a519250d3e5858a4119560d3c49f41ad835a2d8a1e5c08b05b610ec1cb830d15b6347c6fc8039038e24fc146834f155a2dec1fb805d1b1e1b7c36e80130ece02cc3b690ce80fb01f41e5857f1e0a018c5418d1b015611745bb41338e023aa4099446b950636a21e5c08b05b6166c6d582811ca90e0e04582db1b5901f603e8281079501f62bf844d08e60e0c235893100fa12bc726446b88ea164c23544758afe113403e84af0b26393a1c1c08b05b60e0a239cdab0b2636b206ec14d01b9117e37091ac88af1bd40f4430f843e03720d3c037034e264a119c07b061e08cc22b872908bd11b60558b5a88bf02ac5a3927508bd115e055823308ae0ef421f44638e4e484a22bc3bd24ea3c1422b445f9e0a3392119c45f08c636bc236806306a22a0c8888dfb1ca21294025843b0466348479c8e8d1add117e22f828708e5076e2a78397217e1e043e68609248a00dc36a81da88e70ef4032846fa48a31ea22fc4631b5e139c22f836908db02ac5be4463814a32ba22ec03b00c6363c08a86df0dba3e3416a875d090e4392187c07b08ba0c3c72c8dad01562dec01a8f051a3e108e08a897c861f01ec22e830f08463c1423185a51362347479c8d6a88c716946fb430f80f60c3c211c0ab0b4a2de2187c45d00c62a0c2268423061e1f6a211c44d1b56168c211445f80c62a0c01e8bf91f0203dc0c2877b0ef21d74744876706360c74745911509b607fc3e98edb0a39117621a845888b7020c0f44459877a32b40328e5884fb0e5c13e445780ca315221fcb7d00ca2c2a21ac5a5014a32aa211cdb109720f5a20dc6df0106028a166c77b0eba103203ec03500ba0e5c16680f71f0204543bd87790efa0c3c3ae87670dc245a449590cf00fa13a4386440d8cea256c0b8803112490f5e02e8397006e3e0407b82cd0ef61de408a875d0ece24ac18e83350bd64032112cd4500ca318a0fdc3910cea05c44f9407b844a01ec1eb840d03f62f8c2cf8397185a08742a9841483f707ec1eb822500f6106c5f1441f8442196c0ad857288371ca461544158ca63bac84a42e985d2128a0fdc22500f60f5c20684151b562ea40fd80a715f507ee5d48a0b096a0c341de805d21e600d43bd87790efa0b3475487670dc2019408c8113224e01f40fd8404882b089403d8ba3014e089403d8ba3081a0f5c112807b0b3612d41de806515fe28545f68a1700ba43cc01a877b0ef21df41668ea90ece1b8408c8113224e01f40fd81ae881b089403d8c2287af089403d8c2886a725bc224432b8aa6087c19542c58ef61e0c3cf80830e26118c05182c503850cfe601890502f60f5a15ac063096a384c1918bf91506300c699817b1ce242c46c2422780c612d46ce832317f22a0c601817b07cd06b60538c9880f702ac03d40dd922a05fc15a407b80f636ac1a981ad00c606a45c7822713c62d8459d896f16aa06a425a822101ba2e4c394859f172106b66d581ad014a2c42113d207067d06b625a8397061a017487980350ef61de43be82cd0ece) (ReplayFast.packedGroup 6 0x26fc7b9427786620332130cdb509c609f2001c0ab000504c67d78a20800703241cb830d066203340988003239e1f6c26f8941139227143bd877900023c1c3ae876700420c6419a85130aa641542b6862f0bce46e2001c1310662033400186f7170504c619880cd00060e5c18690950ef61d7408080f789be0c6478380f682030cc40668397212a257c1bd83970662033484a895f062e025423e806315062e2207bc5531dda4152001c33104c2033400180a50dee2c32001c331019a098402380c9072e42543bd895f0eba3eac7f58149014a0c545828597072e42543bc87670ef61d74380879f12be12d4186842d1f5e464c841827708c218b426a831d0002000c85d80f7066a404c09889d30a260402130c24106620e5c03180cd12e242ec13085971d0a35da130c06321762a0c1c9831701160e5c84a8c0312be07fc5978b3905ea156c1db8595057a2d04212826085ff0cc429980cc84930edc17f423f888a0af20d5cc7918ce45f464240d3877a0e440248e9b01a6123427e890d1ce60f942d280a51fbe31dc74681ed029208fc0d58249061e0a1c21f430f86ca2c52124c39707861de47448e8d24ea076c1438c5483b7317c48a8cdc835706ac19d8b128357017468f81150836363a0d3c05d006604540d58d8e81a73a6c02483911fbe3c1474681490b4a069c12481db08e60c3c06941db83b60a1c1b2cb3f061e2d620edc1db08ba33741878cfa84933c140528249161249d46284249872202947ef814900923a347828e9b072e092458a8b03160e2c0485f803b043e0a6489e877b05a213548e04249a4ea00dc1cb830d18be287c50d8c4f1896087c1b286fb219a1e2428c8248834f376c22c833b034e341c79c8d5886772e5459e8b27208e0a640bf80b512b1069e0318a8303a6069a19bcb631a0e356437f8e0a81a733c493a8b4e819b01f406980cd056b166c61340b180fa034c06682b5077a0254058432b876e111c80142b5856a01f406980cd0afe074c1cb830d077a0cac5d48afb07760174879877b0ef21df43b386e1219e363c2088bbf0676301c2098c410aa6415486c9083084a30e45ea819708da45ca195c59b01a506c61eb803712560da42f581b0856b01f40698c23019b02ac15a80cd066e15fc0e983970b360dc484a806313c612d41cb830d077a1dec3bc877d20aa3a24370842520b205ec22a8357065511561c68455215e25bc67b8d8f16a9115659d8d4d1b1e26ac66c437180c6278c1cb830d212a24143bd87790efa05ec3ae90550ece1b8421283711aae2d84857845486e312d41918371164a42bc59d43eb969e363c6784337856a03340558397061a0fac052906d066e2c4402e90f30aa61dec3be90830dc231bc6c7815f18b50cde8368149014a0e3425a839709fa3d8423883e5212a3c6419b8edf0ef61b9402e8d8f0cb61e7c627919312de312a1f5c4b50afe074c1cb859b212a1dec3bc877d0eba1d9c37080a5192e0dc45884337872e42543bd879f096a149c19b891702350cde1cb90950ef61e7c25a91931669040608091d4856b166c72240dd843e037207fc6fb24ea182c6808a6301fd0a6e0b581c881ff00dc07f425d814e329a066c397056a09742cd80cd05363952066c59b056a097425a8095077a165c7078323019a2fe46018d2f02f642c46c0425d84ba398c1c980631506397416e85951ae6399c0bf84b917f10bfe222856305790ad61cb82b5014a0cdc1f58cc30537156c7f085011f760bfc14d4337814a0ad42bf81d307d6330c64b833b066d0fae2c98cac867743cc3be86e10ef21d9c3bd875d096a0dc215ac0a5196e164c65a425d8b26391a0d5c6f51ff1034e03e806501a606ac5d18c23056a30aa0d5c1ab04ba0cec0318e45096a278c24283ea890f2cec93a8cd887d70e346c18fdf0156057c5c88a2b1a610cee1c68397061a331465a918d096a4254637877b122e1e7c7838c8b04df0fac2d9852684bb0974031826f096a278c242833a88ab363c682433b896a018c708848b1b060c8c5fc8a831a6205ec7948e6e84df0a1c732425d872e0c346628cb5192e292c8c6832321e6316c3bd87790efa1e7c3ae87670dc209bc0558b1083570e5c0d5838d09fa24341f2833b00c6097425a89e3212a1dec3be879f0dc2149c1438a35071a0f546c78f6119ba25bc67d433b89fa0e3448683e51e5a28d41cb83bd194e12d484a877b0f3e149c8c98f6118ee25bc5819275189506ae0d5833b096a1154242c53d129d11ce598927519a111560d5833b00c6278c188c0ab03ff018c0ff8b651ab643cc74b8a830efa05ec70686e1088e363c8578d0883ff12d4031832321e603dc5fc8a830ef61de4305817b030a061c3ae8e890ece3a2c88a81ff06222cfc59490b117150cee0d5825d850e39220d5cca7067602ac2a78397096a253c3c187130efa1b843bd879f061a46340d58b0918ce01746c78c5102be3f7c1b590af02f6115412e8c8488ab3c1c83e90e109aa04442b6905508aa06f20d5c54f072e12d44a787810f9a18243c187130efa1b843bc87670ef61d743cf830d231a0c8c2398b01143606aa239c4b504de2c0c0af8fdf06d642bc0bd81c9160e09760ad852704ba06f2137c4b500ba24ac88183e50222474c1418a2118ca09bc1e8433b99360cec0558b14867743cc3be86e10ef21d9c3bd875d096a))) (q (q (ReplayFast.packedGroup 6 0x2f046d291e919d634cc69a8e9b046a376c8e18d2a836306ac299832300060ef419880ab06ca0f4c025839f20d602944ad84ff04b60e942cb81b100ba363c81c86df1906116c64741b18a660cc455783bd162a2c140d88b06874b052c05a80ab0116245479c80c90dd63a243b487791b4a47a41d28b7c87a70d940d58597014a3b141e986f72072326a1e9c0ab1d8a2c2a1d2c2db0b2a2e321b2c0ab0356000c7628597014a2c0485e8c5e8363091428b8357130d06ae1918391077a0cc403e8049036202947ef814901560e7c0d583651626330c0d384fd1f250d9605a833100fa3ce40648365171d0e7e05585a51ee906c619180a5036232b421a81b187220cc403e80ab1fbe052474d891502fe1ba437587010eba1b841d28ddb073e0cc403e81d3089a000c6978d07164e034c2bf81b0874b2454374870102fe0e44198807d01563f7c0a48e9b0b4a0e8405a8f39025e0a645aa43a18b4a000c68e439f816a0a640974371806e26221b4c0a518b90d96025811d0722022c19880d309fa393c56d893d065d0cee04582db0b2631bc5648d7a864b0cc459d859301a50c8e055813100061f6c3bc877d1d121b840528309122a335493a8b3686032c8485e8d2683b72c848498ce68263000c1cb83bd061a0cc41808131071a033405584b5212a14cc3bd879f1e0e0294191832505d6154c499905521b210940ed82fb16062cb48b78063120a0a1c7d283d502f610441db84a30d1a41ac19d8b4083b70e5c84a87790ece3a243bd8f070a66000c1de83311632312c66b805d217a433c48281db082205ec1db84a30d1a41ac66f833b89aa4822192ccdb05f62cf2191c003014a0e5c84a877b01560c04186842d1806415406882fb18b906b61cf8b068357000c68f4131860204c40d58003015611ca0d5cc03085a0e5c84a877b00060c340d582fb20aa06b2180c003072e0cc418080a5019a42543bc8e890ece0c8c17d90bd0b2e076a191c0a501562c0c6d28597167d0c060558003072e0cc421680a5019a4254601877b0ef21d9c2cb82ff05f629a458a42ff8f5e2c0217dc033096a0bea156c60108e109f601c90a0835741546834131866203340d586f7026202ac15d413181560cc40668063217602541cb81ab026200ec4a086f701a2165c5c2413180063354762813083570cc40668003072e4254191895f0356097605580a5160106ae0018c0301562c62098c0a518ad032603182ac817302ac59040039e0a000c06482770172097405282ff077a04c41c683311ee6135419f8003019209dc05c8c8903560c0465b41ab82620cfc17f8003019209dc05c8c89161a2914198838d077a3dcc039808b04fa25c463e8c6b17821c1436f8cb90e0226fc8e18cb28263000c06482770172029464a40b9815606ac052833f064a0e5c198838d212a1df4370877b1e0e1e7c25a83bd06763f7c0a4815f017231dc1d08c6481730e5c84a877b0e0204c43bc87671e0e1e7c25a82eb1626293c63890cf224e144c05c433b86760d861758448867f05ac836433b96262f046404325808e090413e8feb0292057c0528449072e42543bd870102621df437087790ece12d419286fb219e2f0430585130172318a192cb030e9a165c58a41ab866a02941cb90950f061c4c3be86e10ef63c1c25a81d3064a0c3464c8b090df609b42a99055190a420c212816b18ce06ac73a811102f602040de853723f90cd60528b09212631e2192c0a5161242f42cb8c9a8603087c2e742eb896a09ba05cc7010f3e056c186842d2106464c1b091c308c215642f383d301723a72064c00305fe0e5c1de830d0662032418082eb0fb6252c3bd817b02fe154c82a8425215e35541c689ab0156352c7b9821f061f135484c42eb85d603240558b83060a1f6a180c2770192000c18087db12961dec783830f02fe41b40af816b1a7e352c27082211d290c3e6cc909301562d72180c2eb04ee03240018e031b6a41b40af8d75122a1bac3708bc101562e0a175c2770192000c17f804701160ef419883931fd602ac0af82eb13f6355448a86eb1d121da43bc8da523d238142ca8e0685d704741cb83bd06620bac7b98e85166e34fc3828b371aee34fc5408035137e08244b28d7085d72d746aa8d99006a05fc104910684fb3f84280905f1f750326055806304ee42ec13e809500060bfc0458397077a0cc4180811d096a42545418c030ef61de43cf8f070ece445420880c9071a3dcc83689ab02be0bac1378c771bae29d46a8879b04924012175c38d011609cc6be8a8504923c6c22182ea81930e5c84a87810eea1dec7838063120a05ec3bc8c03150612d485d8095019207fc19f830f13563f7c0af826d1a8d0c3e3b384810a220d9c1b5836d215e16442cf86831aba154c32983a50d610c0613e806300060bfc0648397077a0cc418084b5212a2a0c4828c030ef605ec1f3879f1e0e0fcc1c68f7304de11240b58d4e860309dc13e8063012a000c17f8397077a0cc425a90951506241460181a90ef605ec180838d1ee61354187815f02d62cbc20f80d0861f12d449980d11e522e22180cb5f21622cc213ec06300060bfc1de8331072609dc85d80ab04fa300c2cb89fb03fd09f603190bb023a0e4c04a80470192022c1de83311fd6057c5418c03061e06a41928a73060209f46a0430f96622ce459f89b504fb) (ReplayFast.packedGroup 6 0xe5c186833101621f6c098877b0eba00a407b80c901a70bec0528b088193000c061c0a518a100a63ed877b0eba0e5c18680f7024e1f6c3bc87671b4a07fc744839700c61204288809702f61df4370877b00e60124001830d04da41541f58425122e05940a0814306ce0db400e802901860a742c8861103d6080c8f7407f8156037400683bd0662029405885330262032417d807f01f22c4a03fc3bd072e0cc425a83c10ef21d9c06482fb1d1214cc052922d00c6025c88a8da502f6104407c838d122e049c08e808b077a0cc413989cf00fe2e22064c397066212d41e087790ece029400180c918ba165c17f40c980060e5c19884b507821de43b38e890a6604741de922d00c6025c88a8da502f6104407c838d122e022c5358d331a5601fe2238249076e128c83587ed1e3603140a34039884e129c6c8897e801b02ac13b807f007200340529093161901fe6d38039801a0e5c01c807f04ee42543bd877d0eba1b847d58bc1014a02ac5844039801a09dc06e807f01560e5c198805d212a1df43708bc10ef6020c4b785330096049c001837b1fd605240528315089200e41228597162a42ec28b800701b60f9423884ff155e096c2d48b17060e260203fc00d0156000c0528c4d05f62c12006c05d00060cc406680c9001a01fc0698393035202ac08b81a7035640e48a28b5c8357381437b8b8483530cc406680c9001a01fc069839300c6017416e80ab150604e20c0c11500663b0a09ccdff0dee2dfa069c2611c0502de1c982dc80ff018c02e812721760c441cb90950ef61d7403190bb1506017403f81a91f56028e6fc839305ba02ac5af407f872e42543bd875d00c62a0c02e8003044e0e4c16e80d31f7a366a006c0c906620334031805d0006012c05b81390302021c4b780ab1fd605240d3800d21762e12006c03900c640e491d81150412378436f824501061c5403f80a3001a0f944d781e2834f349c38280b8810f14cc1988e69010e0aca0c0c5970301061e01c923b0412077a0c0c0c9016e391a09cc0b7071a032419880cd00ba000c6da8ce7027236cc16e8db7207202ac5a441398006339c031922d0dd61b840558d8f1691045e0318a83217636cc16e8db6816f032419880cd00c601740018397120a425454190bb02f61e043bc877d0eea1d9c3708481222a182c2088181035225bc08b8139016e02ac5ac413981562ca208bc96f066203340bd87810eea1df43708411030206a41c68003077a045c05b8dd705ba376a05bc77b0e2a06140c380b707ca11c426a820c822f0e3408b80ab05ba2c8a08bc32b1a5502de3bc8063061a00e409c81591d123a2c3bd84b5058a045c05b418180c642ec1c6800301a6363c4b78449030202ac5a64181896a060405582dd169506066dd8447076e128c341868d0a3636fa069cced19d60b7467440c98662033406981810fb61dec78380f3072e069c8d380c8834f000c0558b1a83030cc406680631f4a10443ed877b1e0e252c0bd90bb150601741de80dd01e636dc1958db281bb01744b787db0ef63c1c3cf836081a70cc406687db0efa1b843bd8f070f3e0174001839700ea424c8e7923b03b6338c175896f19c103260558b4480bb032402e80a518d101ee79284f109fa2734197405d80ba0324191800300c601ec74d80dd1506034c85d927503023372069c33100f60c8c06e80750192000c0d380d3090d069e031805d00f60c8c54180dd1d36025406483910006022c1cb8181006604546c78cf905aa1b740bd84a50ece44542088d691e1e0b2a0c0c39719ae333c11a8553043e08dc66f40dd819202ac59a407b80ba0324198807b0fb61dec78380f31a7901760648323077a0cc406e805d03020294638839f18ce169437b8c6e8303017406e80c9077a05f40c08597044a1c140528c7283030294638417d866201f202ec0dd01920c8c00183bd066206040d3817d00ba0e7c66d90391b09017602e81ab0dee40e46ad41aba17633720bec1a70a660cc406e8075023a03241918003077a165c66d8a850066045437b8ec302f9069e0c0833101ba01d40648323034e00cc08a81ab01a625f46c141ab8646032404a833b1ad9069e00183a119b5060619880dd00ba01d4064832300060ef403d85330302069c0198d8f022a1bdc81c86df1ab635140418715009641ac104895b09aa35441229251001a078a0d3cccd0e0a33720c0c33100f614cc06e8075023a03241918003077a165c6a18cdb150a00e410486f712ca05f66ac81f31af9037606480dd0156029458140dd86460324045806301ba02ac59e8325150642ec59c82db167d037605580c9066201ec59e8597156e2cfa064c17d019249d4052800318a9032619180c902fa060474d80dd08910606001833100f61f6c849877924ea3a2448a80a5189905f676280a501562c2a09ac299043e154c0a5877b0ef23aa471b8135042e06040be81fd000a08b412182d081e7154c10e8e80819302ac07981b103560c8c1de80c9034e0dd481c80a51991069e19181ab036203cc064853300060e5c1de833106f601746c781a70dee1b7437083e50ece1df486791e9082207c470a81b3066d03260a580b5122a3ce406486eb1d122e243b487791b4a44548f48b95082206cc5cb40f3836206ac191800301e6000c1b48003072e245437486eb1d121c0437087690ef2)) (q (ReplayFast.packedGroup 6 0x5bc0e44005800a000c15a400580060014031835b00fe00840068f25000a0474001843b076e252c7d2817b02fe10447938bcf08760e2404782c3127a2462010c00500c6165c03f8003072e0084013894b150605ec0bf8c0517a6469c7958bbc804f2a0c61d4021800a14cc2cb807f00060e5c1de833100fa252c7d2817b02fe18340108439004e01ec7958bc913b20a2203dc003176a27541444021801a000c2cb800500fe01f403180210a22252c0bd8fa5082202c4348868f0fb61dec783817f00f63cac0b7825117920aa42a984df12420b9203dc003072e2ee4013d1a718010016013800d0b2e01fc08e8003072e0ef41868331011a0eec053800501920144792838900f61f6c3bd87790e021d9c05d80cd1ce60ffc78b8fed09ea31dc07c86fb219e144420880ff140a021c4ed40ff87fe38e47e289a081f32be48e18aea819b3c1c1cb830d01f249d40668bb281f33c1c1cb830d019a2bba05dc07f001a0ef419880bb0fb61de403f800d1e4a0eec046811d00060e5c186833101fe1bec93a851113ae2ef404380f9175d03fe79283bb011a04745748af9135a448407c8aea80f70e24028808d023a0ef41988a1300f5032605385330b2e000c1cb83bd066203243ed877b1e0e03fc21c810115e2045e26f81b881ff165c05380c90fb60e5c00180ff0203257c60040ff80fe0e5c00180a7022e04040b7812515e103260018397181230ec57e895f20950016053808d001a165c03f811d00060ef419880ff000a0f842a681270c2a284c4f281b3043e08dc50c400581fe029c299859700fe000c1cb83bd066203243ed811708721dec0808ea923f200140aa8af117923b8c8454005a39e250457580050ee104a610f90d081ff000c08e807f01fe029c00683bd0662049c4d692750176275a093c08d0712014403d40ff80fe10ec05383bb011a04740068003072e03243ed877b0eba045c080816f128e03fc1b685630ac2049c4f483f91351049e08e91cf09be0c644d683e5135103fe00683970006029c08b810104a201fc0b780ff0776049457886fb0a221644347869105520b7a092c00d04a21f6c3bd875d09be0c641f280191309045e0018397234e49d45784101976a473c57440ff832e05a473d801d1d95033610f9055084a04744d0854d0ac203342b740f9888205a44d085611e8a273406283e308420502066c4d5223227f44e640b982de062a03fc0ff00c60cc406690bb005203fc0318003077a2a0c03f8c2f0fb6252c3bc817f02022f4203fc331019a03fc1cb90950ef21d9c2408513066644543bd8f0700c624140c280030b2e2a0c186807f1876280c05c855320aa03e42148e9e80ff03fc1cb90950ef21d9c88a841100c6300c0018597077a0c341db859f00fe130c223849f0aa62f5a080c44700fd03fe0018ba30006308c19880cd000603fc85e8c2b066203341cb90950ef21d9c4918533077a01d41ab8331019a12d41de859f0986254429b8539133620244ce40ff800627c207cc65909ba15b206ec43106f1036e00b911681a7157c11f4087895e1dcc21981830796459a006c00d02fa424c04340c98006030e2cb8c28817310ac1bc408780062bd4043859702fa02e40318003217630aa05cc003069d02c61db84a306fa1642051caff014e2eb2043c003185205f427087db0ef63c1c4ca407f8ece44542088e8920b205ec1db82e880fb000c614405d8c061022014c0031855009e0018ba2801b2f8c001c00d0006012403f4003866202ac03e8027000600a402e80a5162a4514582405d804e0cc437b807c8053000c013833100fa02ac03190bb0dee2df2001c027066202c403e80a30156029400185970dee2c4a001c027001a0cc4058807d00ba110405180ab00c62a0c001895b0b2e00c401489891f562e241db894880070cc4058807d004e018c54183bd0156021c29983550146000c2cb8ddb024a00a401e898909c62c9c0ab892e804f000c00680870162028c198807d0156017419a844101560cc404a80b701721bac82c817b0282005c7f58129004e2d8a05cc6e10ed23694684923b16c902de2cb8df8816300340b3805c8147000c1cb8331015601f405191a7239e0a0458d40a3866201f404380a301560cd2051c00d00ba11044a5817b0282005c4a94087801a012c03fce8d00b901ee1dd823900f60d5a014c00d070636ea006c0ab00fe0c8c014800304ee003404383930146029415d86f71929028e03180b121762a0c0518b84816302c437b9039006604547028ec3014502c60318a830602028e16e8138810f2e0c37b8e02801b09dc03f80290006029400682bb196e315c2cb903919710036006833104ee14cc1de80f904ee01fc0148b83010e0c148f4859f1cd501fe055807f0fb61df4370802900060294184407f866203340148003072e01fc8e791a7017101fe0558331019a1f6c3bc87671b4a00a4001807f01fe2d7203fc02906620c8c06687db0ef63c1c29983bd12de01fc93a8b530aa6087c7aa906a80ff0c8c4b7800300520cc40668533077a33d42a9821f061e41aa014c0ab00fe000c1cb8331005202c425a83c102621de40938e890ece028c117810112be0e4c12e922d1b4a2c8c16e81fe8147000c05180d30185028e1cb84b507821de43b38e89024e000c9168da503fe028c17d8d07016e340a014c07f001a) (ReplayFast.packedGroup 6 0x3f22008c19b0d0e0ad400882ab12de0cfc1cd90950ef61e7c25a8c6923260f943cd8347147628fc655823918a90046039819b0d0e0ad4008839b096a42543bd879f1e0e09bc643401182ba012c22684b5195a0bdc7f581750022038c1d8838d1fbe14047dd82b901da269408040e387360ef47dd83e50782038c39587790e9a31b2008c39b089a0a9400882b9054232a215cc38d01160ec406982f308060fec7ec903b0afa16a433d40119bb632040088c70854b289c516801114510a8664380f918d105761508cad1462321c51d8a3f1956057462a42a192e232b2127c94f1ea2149a0dcc3fb14c9066e0dc819a8473045415c8238837325140528c0c8337000c15a8c9e82a7054c0dc812502a601cc16f82e322e21d643fc80a502f612d415282c305d201442958f130f061c4c6e6817b184a2f3c5dc819b049e0a82174cc271e261dec3be87010dc22f3c5f18937000e3aca161c19718490a963fc817b00da02943ac83bb073242543bd87810ef21e7c3698773126a123c20883430a22309c1618be300a212d43c187131b9a2fd45dc82a504a20a82171c153014a08d201cc65300710b7e2cb80a518510b663e48bc482a7054c09242c384123e5a0a9c1530d0d0ace2cd859f18890a965e78bb913fa00a41368bf4834b0a941e84153834a054c60182d882a7069484f8caf02a60b0c62a833f190d054e0a982fb193d054e03981fd1956045425a80b502a600cc2168f130ef61df43c1879f01061c04370871324c6118406a8f1509a2070c2e887550f9d069603981a5056635bc16ec5971ad90b6e639859718e10ace159800305b60b7471589711a210b762cb8a771a1d0b6e16e804b05b60b7c72c84cd12e234c216fc057071a4084541877d0dc23acc16f89711a410b7e7388d331b7a0ec40b742db8b2e0b6c2cb8057071a408474b8a830efa05ec3708eb307ce3f7c0af8d1e85bb0b24664897118bd0ace16c8033096a0aca16dc1fd1ca90b6665782c98b2e32b20fec3470e5a13bc3cd838d01161adc0fe824901dd0b0e25a8f130ef61e7c783826e834b0b0c25a82c90cb6087c0ad81a485930b24074833f19a50b2608a8033096a0b5463442c386a6056c16142c5888e0b22161c21f0cb612d40d24125824a2d6a008c42d0aae0f6410d872700221d02154c1b31b3907d61cd81f4824b30041548124857342fc84784d0855302941cd82a919250ad61cd82a991ea06c2123c057034308740d0423982b208e2092c12516b5063e2138a42824b091c6fd8c01014a324c092839d0aa6087420a818e854b0a643814125824a091e05b8dfa824b30040528003048e37ec15282a91bc503163f490c9018a04947e1829f0ea50aa66cb8c930552166c2b382b905690aee08a8a2285730124223808b017e057c73a901d14ce3e0c0c982a30b7a17342e2850502f10ad61ce8f1304da1df45078cf08553324c0b2859b0ace487c2a982a88567045416a42a99e263a5c3bd877d02f63c1c370859f0fd248ec6858653241a15b2152cc93213e354a123c0a51bea324c02b8a828417087c123418f8b3e37f20aec39b022a12d40ae8f110ef21df43c1874d0dc21c4c6c780811b9a070c005805b00b2082c1819029031d05860b0921e85431e0c389877b0e021e7c0a79193126e06f41f290628473045425a90bf0ef61df43c180830dc21c4c06b8d8f010237340e183ef000e016c02c820b05da3a4c0fb4177888e05da113c4a7084e08e209dc34900ce3c84907813b044d09ce1cc8272853b000c6f241a5834a3cd41b18d91077d0a4e1ce8399174d0a2626f8f08850f19f42b286768503000c6f1410d867a308408642778006387a114c38b008a3f6c1a490612256019c27f840907b608a41bb833c84e70e7491b40618dde43aa02fc3a70956109c49a805f0f3a153c521405f8312109c49a815b0f3a1e94744877314861c4c7fb805f013612442a881bf00c21a2417c86f284d308ac50042618c260d0212ec377098e3c8211fc399047d095608a8cfe83ff07fc3bd424389ce31ea11fcacd150508f62dd85c8847311c41f28776846f1f24722423580063032116cbe30f92309a114c06707ba0f6c148802e844f0d9c830422582ae2362083d1dd16dd0226083808884073d144f041ff80121b3a0fec3470a460ecc50686b683e7057c05f8be683e319fc73c8503065d007e00f84c9076a259a0f1c50104a9077e1d484ce83b73cf43498643057907265cf8f8717b506e60528c2a8367015c11441b180ae06ae1159100835305040a182d90249033606682a1011e0af20d3d17123e9065621e829281df1854077418b843a0ae20c2c39105e1060e26f8a9882fb45c48bb401f868e007a0b7c08f05c5055610e874482730d2411e40e39bae1cac6e840db933a264435282a480bb036c071805c826311dc3ef8ecc824f019c7fd4125802e0652086c10d005d040630a916c81f3412c87c91c2819b192415140c9822a015c4dc40bb8ef225fa058c4b5194d0106020806480c70e2c031912a810f12e42578e2680ff0e745d1407d87d20fc43d4407b806a09a2032c08f017e00ba031c08f081e0af2014c08f017e01cc0288251005247cc27a89a480331ef400c40298aca34dc8ac40058aca34da001c003050e0012013c38f226d00862009024800b0014014400380062e8c0028064801b)))) (q (q (ReplayFast.packedGroup 6 0x37a403880d504ca33f2086c2770006327c0258f051d1a035e06080031e72357a00ec01b0022007403881851be6324c06a8dfb1bf233fc0868d9700923a3406b410d873a035c0b38023214e3b2c14a817b1c4a1ba475485570456071c10c40d79e72354a06ac04702da256c7f58fdf1bb6384c1548c9880e337cc06b8c9307220e7412a807100923f7c74d8e8d029233fc6e18d53006605fc26780b50dd21bb404187011e6e03540dd812e81ff00d40198ce281af0e440b68fdf192601c602b8dfb0342365a00ec073003a035c03880ff021a32b452081c0821b3c14025895b195a3fac4d88149051a043c08684b90b5232c2087ccc518be323c6418c7308ae1342086c10d0892313463180b5078e1dec3be878301063aa4370871303ee363c0e18299058209fa086c20718b6322c637810b83d21be439383d881ff169465640718096256c85680711e4a3a3407f81c104ce095c84440ff8056042c0198d1e80e342b402580ff136201c44d8804b12b611240d98ce51e7234f207fc39d005603fc67c817f021a3a346c2410d805603fc4be410b873a0adc67c40ff806a00cc67540d7994e392406b80ff0066346207fc4231a31035e02b80d71506390a06bc33f15a20ae4723401d8096007413980d71e0a03fc746807081ff012c74680ff18aa32a437f8c6881ff015c54190bf0ef21df474486e1099e48ec66b40ed822a089206bc01d1c92329c78e894f0ef23a2488d8e42803b012c04580730762007400f90ad087626840768e8d00e2012c1d8843b1d1a067c1c68fdf0292022c4d0854d215a159c74c90bf0ef61df478380830dc2315408a8d8f01ae01541f2810d216a12f490240ed81da32bc72b90511b5d03b62a6804b12b642fc3bd87791e0e3a240d88cab089231ec059c2211d01007e7248e99194d00761d8804b01160d1c396879b064e135400f895b215a10ec1fb89a11eee18ec3238641003a1124038821f07360ec47fa8ab50f7e129425c8e891e6605ec712922a80e335bc6908f39195d007e1a38f2d1c92329c1238da6803b1e6c1c6816722f627cc83d90a7140e00741e4401b8022007c60080ed184608d42cb8c29077a01cc00d875922e20e241dd808d00e208b479289ff078e1dec78380b308822684827854d07ee42d42cf84c081672ee45e786ff184901c63fc917100da0eec046804f07fe39cc03880b31e4a13d407f8f0d021e00bc0f381a31eb2092a059c759045901c61ff83890882058c48584368037165c614808d07c20e2400d87f9032e45c449e875900da0eec03880b3121e105c2c58342816705ec2b0859702e60d0c2c7826e80e30f842b0854d127a10ec0bd83890b2e013c73981b904be05d426a902d02e611fc23b8071029212940e8802f0166309c16c83c70ef61e0c78387010e2615bc09781bf055e2a1a076c23500e6308c2cd80ed1746015c1ad40ed8b2e30a40768ba3073a0f0c3be86e124762ee2076cc27174606e478b8389076610ec1ce83c30ef23a24712817b1e4e3cac0768f2502ea3d1434790d7094503b61ce84cf05b1038e8cd8bf480a72ecc8cd8bc280430e3c1da806d011a10ec20b80d3057a15747ec87f90cde12541188131058e042c01080ef070207b4029401f9802007c11a40c18006343200fc6870022308c082807322e230a4130801f033a03b406080e281db16a407d40e3984e2ee45f18115040d03068b883b500da023402783ff1ce615e427f84f305ae030401780e301d9067600f83b5011a10ec4d0838922e230a4069855d21463eec179866d0ff205ec0ce81970d2a08c4137c49d094a2f8c6138bb9179e082408a814b0cd108c621d8417092a0b5c3378476803f02348b8801f185105ce21d8389082e125411884770ce640b47398172840f37242684105820a30aa0d7c207035d0996019842284c30144177423d8c2a098211ccbd506a230e2113c3ff136d080e1ae81a5829e10b410f81a483c73c6c49d4175921e3c6c20182031a6d03d624985908023004407a812480bf2bbc575820b15f900e60ad803900bd03c674480f0824b000c5b540f58022049407a80a500222bd2071cae1076a01b4071850102f103d607a86871616078c4b7817483c70e745be81cb096a0f143bd8f070da22d420e5c59716f5066e2cb8b7c81eb1a1c07a896f161605d66018b3481eb1a1c03980f5096a0e6c1e2877b0f3e3c1c5a884b504de2dea0aecb1d164624d459340f5809611347f580f502ba05d44e182b882bb03d41c6897113162c2c25a83b1071a022c069804b0afe11341de815d0a023eec11e85a913ea072c20b815082bb0e6c1e28b4716a21dec75482b081eb2c2c0258feb02920e6c07a8501044e2dda07ac4b507360f143bd87791d52057407a8b4a82bb0e6c07a82b11bad03c60c480f1031d054e7e887788247153c115821d038e3e2c0058eaa81eb3a241158eb7205103c62c190ec802304940a98011014a04940a984b50336004407887f902f642fc3c187131b9a2ee2078c3bd002202f425a819b0022048c03983b522e20234614844d05e603d41f2842520ba455432580f1217d048e1de8011017a066c0088c29089a3c741cd87f902f642fc3bc8773184a109c24886850b5230b2082c3bd017903361518647019903d61c580d305e6041469b40ed809e1e840e881e3024603d2071c26504c6) (q (ReplayFast.packedGroup 6 0x2ce0598c0305b902de00880cf003602dc06b81d3073a00dc4a0822f2042298452e80fc81af01c47bf8ce4816f02dc06b80571e3a444484e877b0efa25346b440d78166074c1ce80371282300c8108a7d14f203f205bc0b700ae01c423540cf803e004465385971c8e0e7401b894100e22b3c56580fd23d2167c72540b78166015c1de8071103d02ce1ce8037216205ec3738e2502221ba4839828280e30e742738eb51f621d6c3af8e890efa488a00fc01f0036004401b8071016e09cc0598cc1094e109c896897f09aa1dec3ae8fbd18be033c6648393048225c416d82f701ad033e3ae8fbd18be3ad40768c82816709cc05980cf212a1dec3bc875d1f7a3c7c62c40cf872600dc1de804712e23fac0a490950ef61de43ae85a9063a12a426a80d7026902ce139830b01fe02cc62c8c5d1dca4252059c12b019e00dc18582a7217e43343bd83e50f3e474c0598c6d126a3192059d0bf0f061c4c3be86e10ef61d741f2877902be02cc1418fdf11f204441b5844f08a640f473a41359e3e31b2095d0950ef2033c18592450a9e3ffc63f40ff806e0fb486640cf819e32fa05bc0b7195d035e18583c101ae1dea076c79f0eba0f4414d8c8e816f02dc1178c54816f02dc1c9803707360c2c02389711fd6052425a90950ef61d7418e84d518d2035e3cf842d20ce420a05bc39b01ae00dc05b40d781aa32b4023803707360c2c15390cd0ce20f9426a91b502f207346348447216240740c981990d0103562378cac8183316c8a28c4c816f3dac8664071803e006c0088071056a015c1178c0320422a0c6bf877b0efa253469640b3808e43f2038c011003e02cc038822f1a4101c6008801b003e01c405980b712e2300c6b740b7845e300c74b8d3314a23612059c2b5003d02c61178d1e80e302c40598fbd1a4200dc18d83e5213e35bc8588071050502ce3af877d204102c61ce80370616153c85f918b219a19c436a877b0f02114478387cd236e18240c140659b1e0fd200dc01100ca006a042c30b20a901962cb8c2900ca166c01b8c2709be12d478440658b2e00dc619859b1862137c78484b90b3e30da00dc687003600446118c291856169401b839b00060c5c1de8359181a309c11790950bae01b48a2913517721de42878be309aa1fd4032874d17e901c60bd81110dcd006e0828c2b00220cb401b89410036074c2a790bf0f021f343048037174627dc07e406597722f3c026806480370414008832d185600dc18592450a9e42fc5f28b9d13ba277c89e90cd0ef6060c783874308a215c2008c01100362d6a010c58506b2143c01089688023006c008808516ea01c42cb8b7b014a012c4ad838d01623f7c746814908922c2c59a839d02fe1a5c87b40b18096166c856895b16f22d1c58f80b3089101c6042801100362dd4060807101622dec4e181c0816302945be804b1d1a256c2a7844916162cd410f822b0532118c10a407180e202c45be80d5016e2d1a06ac04b12b6046a05bcb7b014a26c410d8b0b166a05fc7ad40b18096256c0588b9116b22d3459480b389c202da058c54f163e2de45a3844909c202c405940718b4a2dec052804b12b603545be8b0b08c601c206ac21f08910306042801100363c145ba40b781e602c638c820c810b006c57a40719f0e2d1a00ec22b0a9e0e7485f90c30ef61de40048ea91d1223e410c812b0135006e008801b003a021414080710006029464f4071816209dc025895b00060e3408f80d702ce3f7c03880c1022a36841128dce81630ef41458276810b007400d8011010a02dc008801b003a0214052857f1be602c478280d5192e28cc5178c510f9231e40248e9b1d1a3214633813523d2167c64e40d59e0a0e7402b80d500923a6c746876f19e204c466840d581fe0aec68287c919c502c62cd801c810b0ecc2cb808b00e60e342cd80b101da42b406a8185088229ec0b385611fbe021454d8172830b165c0528cad0b2e35b479c8d1e81ab012c856895b0b3602942cb857f1d1a03520b9c507139a11c2042c3fd010a11fa06ac0350056376c06a8cc305b6317426882990436091416886de81ab00d40158ddb073a33e40bf8d8119b6071c06a40ed8b2e391a06ac21b048a061a058c0730096029405880d51e0a047c74680ec821f045467240ed80e63c14025895b071a029404580ed051a043c634804b12b611240aac21f0532239a087c25323920f32076cf050766012c4ad838d01160e7402b80ed1fbe0f0c3bd87790efa3c1c74486e1212e48ec52a8ccf0aa6087c234891e821b0e746b580571e7205fc84b810d19ed03b602b839d07861de43be8e890dc2425c91d8ccc81ab012c4ad859b014a022c0e990ad00e2047c076828d1d1a1f246378c5b1916035414c824507c2472447840ed92b641440878167089203b468e410fa0a2015c1ce84491a3a35ac0ab810e81ab322c0aa8cbc81630ef406a8173030a06744b7811f0342322462b80b1043e04540cf41a18ede34620cfc1d711d50676635876f19a906166538f391a3105ce1c6808b067e29dc0b98fdf0292359c0c28a45191203e46598175849206e40ba41859baa015c1ce810e82e731f469f8449073a015c098c14d021f05fc84b810d8d2e1ba206ac59b046d007600d80a5003901c612d83fd0559007600d8011003a04340388003192101c614e83910006) (ReplayFast.packedGroup 6 0xb2c2a68597014a016c5818b3d0b3e0e7410f8b4101da495a02dc0a500b5017e14c805880b705340458391059615342cb8b0b05320e7402c821f16f501660bf81330dd2425c0048007248e085a01cc01b00aa2cd45a880a5029a0a64585817f00b62df2010c01b16ea0154010801b002200e40528059096a0194035859700be12d411791111ea20572035c597062e0afa032c1cb0236165c02f839d02b60c2c032911102f6101c3bd405f961e0e64213830b22a50166008801b0042015401c8059023602fc223815f209a056c0e5865b00ed00e602a801b014a017c036827300d62e545ac89d313a22e2c01c8b1480d742543bc806b035a03c46eb406b80d603c40fa8b8880db017c008801b00420154223806d172a2d6432d815b00e202fc0af904d00ef087c4894071845e2ca2036c05f0022006c010805500da112411781f5164d01b622390b1203a066415190b102be02fc02383171d8e3fa2035c1f5162501a625a824e80cb12d484a877b0f061e7c3ae8713037a044414183e50a4e0c6c58980011209017e01080550022006c4b88059845e2c7a013c22f004e2c0459180f10ef1015600d8af48043006c02a8059166e2d4c14c8021014a2c341ce817f00b62e142cb8b83043e04c4004800704b1016e2ab822b12ba1ba43808ea924be04ba02cc0550036029402c859701a2112459a84b5016d016600d8b3500360154052844900b2300c58a405987361d34371405580362bdc008801b00aa165c57584b515de017c1018afc80ab2bdc57584b515fe0c2c1cd83c108be1dea015cb0316260a9c58a4027896a25fc8de83c080430bd45a9814d166d007e1cd830b054e437458c401b80560294015801b002200dc1de8073003e165c010800300aa1eac2d4808707821dec3c087790eba1f343ba877306360c741f28003010e0ef42cb87ab1822305c60c8685238e16945e58c13004e2fcc18386b50a6a12c202ac3b500420e3c1de8597011a0c5c4bb85a50b5203ec0ed867109820d642eb861f12a2267406d853b188900860018c0d077a165c18b91710b4a008200fc02b003611340088073003e000c0348c15000600dc1de80bd182227bc4f689eb182e0e6423a904b0776473c26a84e709ca135c3bd877d18262f7c754875d010a1b84035831b085e10cc21886db0b722f2c3c280650012015402d805901423db413d914b0e222fcc14b812880d3004400d802b003e30a401b83bd00e602f4034806d00e20e6423a904b095e473c06b84d5240e1e0c5df82390a561c4c08a87f9034e05ec8a581bd02ae2fea038c3bd017a30e461e80b30b3e03ea036c59b020901a601b830b00d2166c036839908ea412c8e792070ef61de43ae831b0aa60f948b3817d17a901b661c89ff016501a61de80bd006e0c2c61e84752096139c3bd877917da1d742a9831b22ce0f940be8bd8805b0c2c0a990be803f08d4614802b077a01cc00f801b002202f4615859b22e20c5c1de8c27218a087c0168bf4803f30a41de80110056025405e8069006e0c2c50b8bed142a08740e38eb5003e3abc3b1875b0226046403b82050e4e1012034c59b0093309c1ef8be2805b01b41dc852b0b36463c3fc80690b0a065c8a5824d1dba131c88685bd245100ae00d80110d0e0e44015807100fa3c1401680491d363f7c746814901aa0454654904b095e1bfc3c18c650b521c4c3858c74805b3c1401b8ca920961dec3be80830eba1b8418d840d07ca020408a86ff1b1e001c0588167005a008c23389248163318c9288c648103165c62f85a5018101f6008801b0d0e00ac0388391006e0c2c78280b100923a6c7ef8e8d0292035408a8ca9073211d482584af0dfe1dec3be878318e22894510875d01ba1b8438984d70636363c04081c3037a01f402d8059050a0bb437840d598b2313c07c8c4a81633c14058811501aa11d41218cac81ab291c5248cbf18fe491400f40b198ba31640588c4c80e300ac343801b0022015c7828a831a360454070402b80361a1c008802b00e23c142cb811f195e3c14146800308760e440458317077a0e6c07f80d500923a3464f80e918d20ec414c82bd239223dc2d2835881ab0e6c07f80fd01a903fe0fd840d094a441207ecf05051a31ec074810b02ae086c07f8c6881ab3c1462a40718022006c343802b00e23c1421d83910116047c146800301fa0af406a80491d363a348e48cad18d2055407440d59e0a035207ec3b70762328206ac28d195a28fc51d801f18f501c6782811f01aa012474683911e0a035474d8003051a10ec0458cad193e31a407483b1057a0a6410f91c911cd00ae008801b0d0e00ac2cb8f051d3203f2015c6871d32006c782839d08760e44008803701fa01c401582d51fca33e425286df02f61d7418d83e508f211dc0b887e10972396a038c01b07223c141ce8011006e250403880491d363f7c74681490b360432038cf0500e2043c07040ff82ce235a07ec03701fa0c6c1f28d21022a3ce416a870f1add03f61ce877e81db195477540d7988e250462140cf8b2e30aa00fc4e71d6a08743908f8d0ec61c5c0fc80590e4e06ba00dc01b014a007a05bc553034902c62738474803f007c05882c90162033c00f859b002212d465580b3806e0a22058c0cf003e165c00d8011016e02c402b8597008e02cc6019021150635f43bd81f30ef9))) (q (q (ReplayFast.packedGroup 6 0x2ac6158011014e009c2248ba3043e08ac01487bf01c609c2013c0250022029c020803109be009c5d4404197f609a45cf4031843e3e42015ce89012e425c0964027843e009a014ce891d7a459488040278456153c85f81ff218500960028c0080430ecc790852900ce0d2428f808b071a1cb43cd80ef04923b24093401f81160e340ba4005800a165c00880ab185200142cd80110156029c5d1839d000a007c008802501563c8c0188027078a1dec783877900ce0d2428f8a7f021208f41d9802b0b8201142a98c0312522f3c6128029082e008409081e309aa093414f92170ad900c600880ab003e029c0028c23006236ac5d4821d073a154c20a82b28063004405580a717460e745f186cd01e500ae00880ab003e308a012c011015600142cb8c290892004405380ab17460044055801f18460e74136401f8022170400280450712007c79280270692019c818837320c20ecc53f851f064e0fdc7d4904f051e00940f5401f800a165c008802713460102002c011015630ac0018031005600440028389206244ac27990611fb629fc1a4804500b2007c7d4810904c614bc09d401f80ce483c19e8fb906ee007a018c02b002200141c4906122560d240339031008a00c40208ffb00b2015481381ea80b3308483c829080ab01541bb83b11d920a44751810280ab019c19e8c211d463ea2020c389225626cc12e891c8063004400280ab18520ce400883890dfa44ac26a8211156900ae00880ab181900160028027802202ac11a401d8456062a00dc0ab002100160138011015630ac00e80110156029c00d811d0692019c11e802b15da0e2c1f28f7b09e600c45d3872b02b2053c0ad8b99173600145cf40319e221de40788c24805700440538c3b175603c405d401d803a00441a4806707620cf420b811d047a00ac1c5822909a63d9c069402b8036396400ec01d004f0c4c008401f84c6040a00ec01101563c8c1d880a7003604741cd80111e4214441a48067047a0f143bd87810f3e1f3400e813915da018c1f29193004e469200ecbab0aae00aa00dc0110156007c61a801f002202ac00d801d185e2e94017c18912e6412a00fc01d0036007c1398011015601d425a8c3d0146109c1e28a830ef2002c82d401f8022006c00e80ab096a253c3bc8c2501e22e8a00dc011003630ac00f839b0a9e00441d88f210a22006c00e8f23174a253c3c087cd005708ac2c4401f803e00441a4806707620cf420c8f21023a01147fd8021098e13f4610852f03d6098c09080eb01be0dbc83040218692019c1d8833d082e08f4022897b02a207b40758508803f007c1cd854f00220ec4790851100363c8c4a787810f9a161c34185890f061c4c3bd8f070692019c19e8417003a159c02283bd040200ac0478447008200840178bef0986498425084d502f604dc09e897b03ba244404482e5150d00ae2a7839b129e1de42b38f41004e083c798402784562e6a010c01107623c84100801f00360d24033833d082e1064022808f008200bc010897b098e19ac08185ad120500862b3801107ca2444044806900422a1a00fc39b0a9e00441d88f210a22006c791894f0f021f342c3858905f2120c3e0877b1e0e46dc34587f30e920d2455a84d512f60f947bd836f0cb6193c3258ea90f3e019c19e8419003a01148c98f01003e0724100802f0112008617080c705cd007e1a48f7b06de25ec03383b1067a105c022805d005e071410b401d814e004200dc34900ce0ec419e84170e5a1e6c2ff84090cd6039c8364019930a05ac12881cf003207b2008c01100b60074010801b003e0e7402a895b1d3605c40188941127236aa00ec59b0055006e00d8b750042016c02a801f073a006c0138317061612d41e0877b0eba3ef475a801d0aa6420c02c806500d71d7418580f680cb2cec5928165243d00762cd801c80b3006c5a3401d8042015402d801f00360074810822f0ef62ca43ae8eb505362d32015c01b16fa00760108055003a3a6c02d801b24dd007600d8b75003e0154010801d02ca016c2a7839b061612d484a88e90ef61de42128ea91d1208ac4ae910102f600248d18142803f016400d8b0a803b0164015805b0036007c00e8b36803f016c85f877b0eba1de492280210036015418591a9003e0a6c596402b803615fc013830b00562c3202dc02700362dea01cc441011e058c05f804d14ce3e0c0c887ef232209e2013c02700360492013c03900aa009c01082cd217d009e00d805b00aa00841208597014a009c5ba405b80360154010824100b60e6c02c83c10ef61d740328031007603945908b190fd62c02032c01b00aa0084120805b023e0ec41de8597062e0c7426a85a9098616941ac8c2112da23f44c88951036a07644968b47012207ba02dc4b516e9016605280548073006c0cd402397720fb461140218042015401c801b0022008c5a881cb02ce0e447ef80588047008402a83910072059c7ef801b00220c5c02d81ad16b22d0c011822b0e42376a02dc39102ce3f7c18b802316f601660f08b4680470e440b38fdf0882008c0a0904d214e0bf415180cd0b7a173477791468073006c00880550072165c02d8059035a375c6ed823f0b362d5202ccb35014a0534032839d03960a6410f855300b101962cb830b16262c3c1cc84332305016e01c801b004201545a8808b0722) (ReplayFast.packedGroup 6 0x154c0458e9b1e4a18948568063043e00e40298f39000a00741d18021004900f600c8051007a01dc00c838500e602bc05689fd184a308c57a911b1e4a01f4374806507fe39cc3808bcf09ea470c71c8bf508ee199c1bf407d984a06045dc40778032014401e8019070a0ebc0288073015e02b457a8c251846446c3748701079e27f478b8329177211940478076807b01040018011074e154c74d8625043e00147468052804f24d43ce8e892236102c01340198032168401e4019803200ec05680c28077165c02140198b42000c03e8053015600742b3803b0b3600a41b8872300461d8c3ad87271d0e006203ec03b1e0a00440af80bf0156007402385670aa601e4020844721623fa480e8a671d8e0a8c2cd802902c20dc40114079874e3d7c03c407580ea189200cc0d90032189203dc5f9050d01e61858f848077165c01d4077984a41145e7403b807600f40568c00807700ec61480ad008600ee03b803b015a2ee203bc039007701ec01d807700f202b4613407b807601dc01480798e461d94372923a807701dc7bf8599002201dc001839100ae48ec79c86df00a600ec0b38fdf004500ee0e3821d09ce00ec18587150eba09f40f280cb063d01de03c8077003901e605780ad15e901de055800280eb0e8c105406780ce189410f865b11d9018e1c88441057a158403181951e8901c649a862480430e3401089a31365019e1678066809f013c1c2834d0bee295c194406d876e0b1200ac015068a105c036406f9faa096c301847080db3c6c4a1406ba1061ba484b404da0fe013402c403589c200d4104898e80d30ea4091406780a207c2010c321004101961c4822680c70ff44e6404da0fe01441a280151236250c20b85030811005e1d4804c8027003405580ad0046004c0298f0502ce008c08f8001007201744ad801700c63b2a02ec1670c4a01741124013803a015c0bf81df0dd21bac3708f050e02020c00e8035000200e403c80b5029607dc77d81d506be004a031c17b02ce017c14a8e8d002e429a02fc3a90aae08ac0e38975013501761c8825b0bfa180c8c34055815a02ac1c88fdf02ce05b402a405b80723ce402940558072014c79c801c801b0034611404d84563a9c225400d800601542d58ba3001a02bc2bf8af518520134612911b0dd21d742d78059184e1c8c600404d8b5e2bd402b83a9184e016c600804d0dbe1ba46c781df1c4a2ee48ef8bce80b72bd41a28a11023e2ee408a822b11dd01661d583451286014400a891b09ea0f6c20e82750a5e01ba026c4df1e0e1d7402c920a801b02bc02d907f15e60ea457a8c29181a30042a7830d006e0034612911b1d86063437486eb022a2f3c3ae86e11772058c05f8f3e801b2bd483f8c01006e30a46068af3075a1b743ad8d8f22520c6c5dc811107ca013400687ef089204c45e7405b984e30a43b58c0c80b30c64325838680ab000c02a85ab174616bc02c8af5184e2f8c03d8c2480b301642d7805b15ea309c5f183711801016e25d8a11023e16c457a8c2717c630a45dc8c2d0412138408a88e111ba237c75f86af11c501662d78af5184e2f8c3828c0c80ab02bc00140018002041a029c0011ac501260008ac4808b00045b84043800238ca020c0011c5d00fe0008df0807b00046f6403980023452018c0011c6900be0008d64805b000469d402b80022cca014c0011c61009e0008b68804b000470b40238002368a00ec00116dd006e0008ca48023000471640039836000600880ab069e004405580030b2e30ac00e90bf0ef23a2400d84d5226a00040d5401b803a42fc3bc8e890ef63aa400d801101560e748978fc3038a155c115802d12ba0864212817b02fe0a540a38bce80370044055801b003a004400180ab004645148114023a47a004200dc0cf000500160a6805e800700440558c29002202ac00880a7000600945d1802f046a00444d18c2a8007006c00880a700060a4c00288ff077e1dec6138003003a309400880a7052601ac11f8ba4800b004405380030526309425783bf0ef63c1c3ae8c270022008c00e80a7000a43d4000803b004e480408b8a83173d009e11f8b98804b000c61240238092007600d80248007006c0018011014e08d41d889a306962d5c2888ba3185608ac90a4003803a3c8c012800300520e74888877b00d6309a001c025003a3c8c0158003077a00141ca8011014e2e946188c0f073a444426f802712821dec3bc83e5004600047838e89212e2f444c591590a9a06dc5fb402b804a0074791802923424442014c34f0021009e26f83190ebe1df403f83c2803b00440558011014e2e8c00e8011046a268c613839d004e00740128011046a268c03383b70202047421d800509be25048d383c300021dec3bc8f070eba3a2418c9097012e0f940bd8751005248045d781690a4a06a40628bbb08f6255c26380f48053014c01c8117178d009e008801d004a08d44d189bb0022029c5d1839d227a0f0c000803b007a00ac3bc401d8022009c00e803f12b500766158027003a0044021811d046a019c1d881010052088c1a5897916ae105c20c85210ce600c405c8120806314fc8a54029804e007400880a7065a00940029201184e469c1348b98803b30ac00e85ad004a2f8c2738c2d097208ca00ec011014e0074613914517c500760028bdd1742007460340278022)) (q (ReplayFast.packedGroup 5 0xc2003c003000a000404a800d1855000e00480030002004400f8031000202540e98012800700240038003000201540084009815a30a40008095001a033a003c023015a2f8a000c007015a0002003c00b002e00044fc8c29185627f42a78009184a0054613800f15ea032403c8007006a2ee46008bcf17ea159402740158a6600246128189084e002c00b8c2b1852153c0008069004e2f8c6068059015e300403c8af48013002c00b8c2b075227f461489f9000211340048c01003a41fc613822b001e2bd470c80070ed61ba45e78c0d1e0e013400a86d10aca2fd200ecbe30002002c00b8c2b1852112c10e8ebd0f7e48442d88c2c8013002c00b8c2b185200745dc802507ca00240ad814f17ea2f3c8ac8020801300940058017185630a4004802197c60c2c1d4854f04563e9c0e3821d0075002600480211859002600e8bb9004a0f94185800b002e30ac1d48c290a9e00a45e79159001100a6216903724c500260058017185608ac61486530752153c2268bf501c60c1c10f820b0f7e00a45e78e891d7a0a54109817700120272012c001015e2bd401b80250eb60c6a012ce890016005c7db8c2a804316c4000401d800202bc7bf8af4802f0014614400f815e0002005c5ab0003000c005803900420ea411580ab003a000402b80331e15002e0108047007a002c312816b012602ac1b5800f002e02fc0a290af052a05ec01240178042010c003802d0056015c00b400f80161894055833f007a00841d4800f008200bc022803f00ae0c2c2ab806a801f002c312816b04a20cfc01e844d02c207b42d6807b05cd002e0ad800b0042003c115821f12110106010800700a5003e01e8042801700f4021802102be0ea41058052800f001c00583a9001e001a01ec047048202ac7f5862512e2052400e805700420ea411580990dd21c0451b8052800f10b42a783a900d608ec0038707246500ee2288f8a806b24d40c7879c801f003c7ce402985a60852013c22b00c209aa012c05f00450086018801f800a00ea00cc01b014a000a002c5a1000a000c00f8011015600641c68023043a154c09f801d00ae0084312865b006a00a40fe8025004e0c341d1804100d6014c0368039023e0004037824511c9008600e801912de0cfc02d401f8032012c4ad80ab003a007c0298f39215a00e200fc023013e00e408f800100b900162d08005000600641c68553027e0124055802100820edc01e816f003e26ac0298075004900f600e8019071a022c22685670072047c0008f3900a6245c03340218156007402b8fdf02923ff40c780010f3a26ac03840058b4200f41db85670032012409f80030022) (ReplayFast.packedGroup 1 0xa02a400180ad00022e8a002c0010031000e00d80018002001c00180ad0021000e04a80010006001c02a80128007001c0018005015a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26542 : (runProg 6 (evenMask 217) (s26542,get4 s26542 0) p26542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4084 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R Z6079 u6 6),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2162,(R (R (R Z6994 u6 6) u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2981 121),Z7755,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z4476 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),Z6272,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2381,Z7092,Z2381,Z2381⟩,Z3210⟩,⟨⟨(R u27 Z531 27),(R Z5020 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1598 91),Z6731,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2586,Z7251,Z2586,Z2586⟩,Z3443⟩,⟨⟨(R u16 Z727 16),(R Z5603 u96 96),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u101 Z1903 101),Z6870,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2819,Z7392,Z2819,Z2819⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4180,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,Z6105,Z1113,Z1113⟩,⟨(R Z2221 u108 108),(R Z7013 u6 6),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3100,Z7784,Z3100,Z3100⟩⟩,⟨⟨(R Z352 u87 87),(R Z4564 u36 36),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1494 u85 85),Z6396,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,Z7143,Z2432,Z2432⟩,Z3268⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5139 u96 96),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1749,Z6758,Z1749,Z1749⟩,⟨Z2623,(R (R Z7276 u44 44) u108 108),Z2623,Z2623⟩,Z3517⟩,⟨⟨(R Z772 u80 80),(R Z5774 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1970 37),(R Z6891 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R u88 Z2895 88) 120),(R (R Z7532 u44 44) u108 108),(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4296 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1318,(R (R Z6144 u44 44) u108 108),Z1318,Z1318⟩,⟨(R u101 Z2311 101),(R Z7031 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3142 121),Z7817,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4672,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1511,Z6600,Z1511,Z1511⟩,⟨(R (R Z2486 u80 80) u108 108),Z7165,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R u120 Z3301 120)⟩,⟨⟨Z666,(R Z5236 u96 96),Z666,Z666⟩,⟨Z1815,Z6778,Z1815,Z1815⟩,⟨(R u120 Z2678 120),Z7315,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3577⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z6002 u44 44) u108 108),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6914 u6 6),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),Z7688,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4380 u87 87) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1379 91),(R (R Z6207 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),Z7052,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3188,Z7836,Z3188,Z3188⟩⟩,⟨⟨Z492,(R Z4946 u84 84),Z492,Z492⟩,⟨(R (R Z1548 u86 86) u96 96),Z6654,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2554,Z7204,Z2554,Z2554⟩,Z3353⟩,⟨⟨Z703,(R Z5437 u86 86),Z703,Z703⟩,⟨(R u37 Z1883 37),Z6844,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),Z7369,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩,⟨⟨Z906,(R Z6057 u6 6),Z906,Z906⟩,⟨(R u121 Z2106 121),(R Z6951 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),Z7721,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4115,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,(R Z6086 u6 6),Z1005,Z1005⟩,⟨(R Z2166 u108 108),(R Z6998 u6 6),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7759,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4512,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u27 Z1402 27),Z6289,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z7122,Z2392,Z2392⟩,Z3233⟩,⟨⟨(R u91 Z548 91),(R (R Z5088 u86 86) u87 87),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1628 u24 24),Z6738,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2590,Z7255,Z2590,Z2590⟩,Z3463⟩,⟨⟨(R u16 Z733 16),(R Z5616 u36 36),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 Z1936 101),Z6875,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2829 u56 56),Z7512,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4216 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1163 21),Z6116,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z2281 37),(R (R (R Z7019 u6 6) u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3105,Z7791,Z3105,Z3105⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4584 u36 36),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1499 u85 85),(R (R Z6508 u44 44) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,(R (R Z7153 u44 44) u108 108),Z2438,Z2438⟩,Z3276⟩,⟨⟨Z621,(R Z5145 u96 96),Z621,Z621⟩,⟨Z1760,Z6762,Z1760,Z1760⟩,⟨Z2632,Z7282,Z2632,Z2632⟩,Z3525⟩,⟨⟨(R u16 Z778 16),(R Z5788 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 Z1974 37),(R Z6897 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u88 Z2900 88) 120),(R (R Z7547 u44 44) u108 108),(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4316 u86 86) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,Z6151,Z1330,Z1330⟩,⟨(R u101 Z2320 101),(R Z7035 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),(R (R Z7821 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨Z1515,Z6618,Z1515,Z1515⟩,⟨(R u121 Z2519 121),Z7170,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3313 u96 96)⟩,⟨⟨Z671,(R (R Z5321 u84 84) u86 86),Z671,Z671⟩,⟨Z1848,Z6800,Z1848,Z1848⟩,⟨(R u120 Z2690 120),(R (R Z7346 u44 44) u108 108),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3591⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6007,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u72 Z2046 72),(R Z6922 u6 6),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u121 Z2937 121),Z7694,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4412 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1383 91),Z6222,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,(R (R Z7061 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3196,Z7840,Z3196,Z3196⟩⟩,⟨⟨Z499,(R (R Z4956 u36 36) u86 86),Z499,Z499⟩,⟨(R u27 Z1554 27),(R Z6714 u6 6),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2561,Z7210,Z2561,Z2561⟩,Z3384⟩,⟨⟨Z707,(R (R (R Z5454 u36 36) u86 86) u96 96),Z707,Z707⟩,⟨(R u101 Z1890 101),Z6848,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2760,(R (R Z7378 u44 44) u108 108),Z2760,Z2760⟩,Z3645⟩,⟨⟨Z929,(R Z6064 u6 6),Z929,Z929⟩,⟨Z2126,(R Z6955 u6 6),Z2126,Z2126⟩,⟨(R u57 Z2953 57),Z7739,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4144,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z6091 u6 6),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2170,(R Z7004 u6 6),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7764,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4528 u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1424 91),Z6364,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z7128,Z2406,Z2406⟩,Z3257⟩,⟨⟨Z565,(R Z5099 u86 86),Z565,Z565⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6744,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,Z7263,Z2594,Z2594⟩,Z3472⟩,⟨⟨Z761,(R (R Z5710 u36 36) u96 96),Z761,Z761⟩,⟨(R u101 Z1940 101),Z6879,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2858 u87 87),Z7519,(R Z2858 u87 87),(R Z2858 u87 87)⟩,Z3718⟩⟩,⟨⟨⟨Z35,(R (R Z4256 u84 84) u86 86),Z35,Z35⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6130,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R Z7023 u6 6),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),(R (R Z7799 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4612,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1503,Z6536,Z1503,Z1503⟩,⟨(R u16 Z2445 16),(R (R Z7157 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z640 u5 5),(R Z5156 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1765,Z6769,Z1765,Z1765⟩,⟨Z2646,Z7288,Z2646,Z2646⟩,Z3564⟩,⟨⟨(R u16 Z784 16),Z5962,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1995 101),(R Z6903 u6 6),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u88 Z2905 88) 120),(R (R Z7551 u44 44) u108 108),(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4332 u36 36) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1350,Z6162,Z1350,Z1350⟩,⟨Z2335,Z7043,Z2335,Z2335⟩,⟨Z3167,(R (R Z7825 u44 44) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z475,Z4724,Z475,Z475⟩,⟨Z1521,(R (R Z6632 u44 44) u108 108),Z1521,Z1521⟩,⟨(R u121 Z2532 121),Z7178,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3321⟩,⟨⟨Z677,(R (R Z5375 u36 36) u84 84),Z677,Z677⟩,⟨(R Z1865 u108 108),(R (R Z6832 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 Z2708 37),Z7351,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3613⟩,⟨⟨(R Z878 u85 85),Z6021,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u120 (R u72 Z2057 72) 120),(R Z6926 u6 6),(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u121 Z2941 121),(R (R Z7705 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4432 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1388 91),Z6232,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,Z7065,Z2369,Z2369⟩,⟨Z3202,Z7846,Z3202,Z3202⟩⟩,⟨⟨Z507,Z4979,Z507,Z507⟩,⟨(R u27 Z1564 27),(R Z6721 u6 6),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2571,Z7238,Z2571,Z2571⟩,Z3403⟩,⟨⟨Z717,(R (R Z5470 u36 36) u86 86),Z717,Z717⟩,⟨(R u101 Z1894 101),Z6860,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7383,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3665⟩,⟨⟨(R Z933 u84 84),(R Z6069 u6 6),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2137,(R Z6982 u6 6),Z2137,Z2137⟩,⟨(R u121 Z2973 121),Z7745,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z6100 u6 6),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2214,(R Z7008 u6 6),Z2214,Z2214⟩,⟨Z3074,Z7771,Z3074,Z3074⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4548 u96 96),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1455 21),Z6378,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2418,Z7134,Z2418,Z2418⟩,Z3262⟩,⟨⟨(R u16 Z582 16),Z5120,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6748,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2606,(R (R Z7272 u44 44) u108 108),Z2606,Z2606⟩,Z3496⟩,⟨⟨Z766,(R Z5760 u36 36),Z766,Z766⟩,⟨(R u37 Z1960 37),(R Z6884 u6 6),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2891 120),Z7525,(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4280 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6138,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2299,(R Z7027 u6 6),Z2299,Z2299⟩,⟨(R u121 Z3132 121),Z7810,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4652,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1507,Z6556,Z1507,Z1507⟩,⟨(R u16 Z2455 16),Z7161,(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u120 Z3292 120)⟩,⟨⟨Z647,Z5175,Z647,Z647⟩,⟨Z1799,Z6774,Z1799,Z1799⟩,⟨Z2656,Z7310,Z2656,Z2656⟩,Z3570⟩,⟨⟨(R u16 Z796 16),Z5986,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1999 101),(R (R (R Z6910 u6 6) u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),Z7556,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4360 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1357,Z6190,Z1357,Z1357⟩,⟨Z2345,Z7048,Z2345,Z2345⟩,⟨Z3175,(R (R Z7830 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z482,Z4908,Z482,Z482⟩,⟨Z1533,(R (R Z6640 u44 44) u108 108),Z1533,Z1533⟩,⟨Z2548,Z7184,Z2548,Z2548⟩,Z3339⟩,⟨⟨(R u16 Z684 16),(R Z5431 u86 86),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R Z1870 u108 108),Z6837,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7359,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3620⟩,⟨⟨Z896,(R Z6037 u6 6),Z896,Z896⟩,⟨(R u57 Z2080 57),(R Z6930 u6 6),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2945 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3841⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4460,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z6265 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2377,Z7085,Z2377,Z2377⟩,Z3206⟩,⟨⟨Z511,Z4994,Z511,Z511⟩,⟨(R u27 Z1571 27),(R Z6726 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,Z7245,Z2580,Z2580⟩,Z3418⟩,⟨⟨(R Z723 u80 80),(R (R Z5550 u36 36) u87 87),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u101 Z1898 101),(R (R Z6865 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,Z7387,Z2784,Z2784⟩,Z3689⟩,⟨⟨(R u27 Z941 27),(R (R (R Z6074 u6 6) u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2150,(R Z6987 u6 6),Z2150,Z2150⟩,⟨(R u121 Z2977 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z6081 u6 6),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2163,(R Z6995 u6 6),Z2163,Z2163⟩,⟨(R u121 Z2982 121),Z7756,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4488,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1398 27),Z6274,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z7093,Z2382,Z2382⟩,Z3211⟩,⟨⟨(R u91 Z541 91),Z5061,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u16 Z1609 16),Z6732,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2587,Z7252,Z2587,Z2587⟩,Z3446⟩,⟨⟨(R u16 Z728 16),(R Z5605 u96 96),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 Z1904 101),Z6871,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2821,Z7393,Z2821,Z2821⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4184,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1121 u6 6) u24 24),Z6106,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨Z2222,(R (R (R Z7016 u6 6) u44 44) u108 108),Z2222,Z2222⟩,⟨(R Z3101 u108 108),Z7786,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4568 u36 36),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1495 u85 85),(R (R Z6505 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,Z7144,Z2434,Z2434⟩,Z3270⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5141 u96 96),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1750,Z6759,Z1750,Z1750⟩,⟨Z2626,Z7279,Z2626,Z2626⟩,Z3519⟩,⟨⟨(R Z773 u80 80),(R Z5776 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1971 37),(R (R (R Z6894 u6 6) u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2896 120),(R (R Z7539 u44 44) u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4304 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1319,Z6146,Z1319,Z1319⟩,⟨(R u101 Z2313 101),(R Z7032 u6 6),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),(R (R Z7818 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4676,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1512,(R (R Z6602 u44 44) u108 108),Z1512,Z1512⟩,⟨(R (R Z2487 u80 80) u108 108),Z7167,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3302⟩,⟨⟨Z668,(R Z5265 u96 96),Z668,Z668⟩,⟨Z1817,Z6795,Z1817,Z1817⟩,⟨(R u120 Z2679 120),Z7317,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3578⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z6004 u44 44) u108 108),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6916 u6 6),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4384 u36 36) u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1380 91),Z6209,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),Z7054,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,Z7837,Z3192,Z3192⟩⟩,⟨⟨Z495,(R Z4949 u84 84),Z495,Z495⟩,⟨(R Z1549 u96 96),Z6672,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2557,Z7205,Z2557,Z2557⟩,Z3355⟩,⟨⟨Z704,(R Z5440 u86 86),Z704,Z704⟩,⟨(R u37 Z1885 37),Z6845,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R (R Z7370 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩,⟨⟨Z907,(R Z6059 u6 6),Z907,Z907⟩,⟨Z2112,(R (R (R Z6952 u6 6) u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R (R Z7734 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4124,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1009,(R Z6087 u6 6),Z1009,Z1009⟩,⟨(R Z2167 u108 108),(R Z6999 u6 6),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7760,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4516 u36 36) u96 96),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1403 27),Z6291,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,Z7124,Z2394,Z2394⟩,Z3234⟩,⟨⟨(R u91 Z550 91),(R Z5089 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6741 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2591,Z7256,Z2591,Z2591⟩,Z3469⟩,⟨⟨(R u16 Z734 16),(R Z5656 u96 96),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u101 Z1937 101),Z6876,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2833 120),(R (R Z7515 u44 44) u108 108),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1164 21),Z6126,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2284 37),(R (R (R Z7020 u6 6) u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),Z7794,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4588 u36 36),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1500,Z6510,Z1500,Z1500⟩,⟨(R u16 Z2439 16),(R (R Z7154 u44 44) u108 108),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3277⟩,⟨⟨Z634,(R Z5147 u96 96),Z634,Z634⟩,⟨Z1761,Z6763,Z1761,Z1761⟩,⟨Z2639,Z7284,Z2639,Z2639⟩,Z3531⟩,⟨⟨(R u16 Z780 16),(R Z5954 u6 6),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1985 101),(R Z6898 u6 6),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 (R u88 Z2901 88) 120),(R (R Z7548 u44 44) u108 108),(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4320 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1331,Z6155,Z1331,Z1331⟩,⟨(R u101 Z2322 101),Z7037,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,(R (R Z7822 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z469,Z4700,Z469,Z469⟩,⟨Z1516,(R (R Z6629 u44 44) u108 108),Z1516,Z1516⟩,⟨(R u121 Z2523 121),Z7171,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3317⟩,⟨⟨(R u16 Z672 16),(R (R Z5322 u84 84) u86 86),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1854,Z6801,Z1854,Z1854⟩,⟨(R Z2697 u84 84),Z7347,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3593⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6010,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u120 Z2054 120),(R Z6923 u6 6),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2938 121),Z7695,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4416 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1384 91),Z6224,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2366,Z7062,Z2366,Z2366⟩,⟨Z3197,Z7841,Z3197,Z3197⟩⟩,⟨⟨Z501,(R Z4959 u86 86),Z501,Z501⟩,⟨(R u27 Z1558 27),(R Z6715 u6 6),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2563,Z7212,Z2563,Z2563⟩,Z3385⟩,⟨⟨Z714,(R (R Z5463 u86 86) u96 96),Z714,Z714⟩,⟨(R u101 Z1891 101),(R (R Z6849 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2771,(R (R Z7379 u44 44) u108 108),Z2771,Z2771⟩,Z3649⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z6065 u6 6),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2134,(R Z6956 u6 6),Z2134,Z2134⟩,⟨(R u57 Z2954 57),Z7740,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4148 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z6092 u6 6),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2188,(R Z7005 u6 6),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7766,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4532 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z1430 91),Z6368,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R (R Z7130 u44 44) u108 108),Z2414,Z2414⟩,Z3258⟩,⟨⟨(R u16 Z570 16),(R Z5100 u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6745,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2597,Z7264,Z2597,Z2597⟩,Z3475⟩,⟨⟨Z763,(R (R Z5711 u36 36) u96 96),Z763,Z763⟩,⟨(R u101 Z1941 101),Z6880,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2886 120),Z7522,(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4264 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6131,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),(R Z7024 u6 6),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3117 57),(R (R Z7800 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨Z1504,Z6538,Z1504,Z1504⟩,⟨Z2449,Z7158,Z2449,Z2449⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z642 u5 5),Z5158,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1786 u36 36),Z6771,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,Z7290,Z2647,Z2647⟩,Z3566⟩,⟨⟨(R u16 Z787 16),Z5966,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1996 101),(R Z6906 u6 6),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2906 120),Z7552,(R u120 Z2906 120),(R u120 Z2906 120)⟩,Z3784⟩⟩,⟨⟨⟨Z87,(R Z4344 u86 86),Z87,Z87⟩,⟨Z1351,Z6170,Z1351,Z1351⟩,⟨Z2336,Z7044,Z2336,Z2336⟩,⟨Z3172,(R (R Z7826 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z478,Z4728,Z478,Z478⟩,⟨Z1524,(R (R Z6637 u44 44) u108 108),Z1524,Z1524⟩,⟨Z2537,(R (R Z7181 u44 44) u108 108),Z2537,Z2537⟩,Z3326⟩,⟨⟨Z678,(R (R Z5376 u36 36) u84 84),Z678,Z678⟩,⟨(R Z1866 u108 108),Z6833,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7355 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3614⟩,⟨⟨Z883,Z6023,Z883,Z883⟩,⟨(R u57 Z2067 57),(R Z6927 u6 6),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),Z7709,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3835⟩⟩,⟨⟨⟨Z139,Z4436,Z139,Z139⟩,⟨(R u91 Z1389 91),Z6240,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z7066,Z2371,Z2371⟩,Z3203⟩,⟨⟨Z508,(R Z4980 u96 96),Z508,Z508⟩,⟨(R u27 Z1565 27),(R Z6722 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,(R (R Z7241 u44 44) u108 108),Z2573,Z2573⟩,Z3410⟩,⟨⟨(R Z718 u80 80),(R (R Z5472 u36 36) u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u101 Z1895 101),Z6862,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2778 u38 38),Z7384,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨(R Z934 u86 86),(R Z6070 u6 6),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z2138 u44 44),(R Z6983 u6 6),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7748 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1100 21),Z6101,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2217 u108 108),(R (R (R Z7009 u6 6) u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3075 u44 44),Z7774,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4552 u96 96),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1470,Z6392,Z1470,Z1470⟩,⟨Z2427,Z7135,Z2427,Z2427⟩,Z3264⟩,⟨⟨(R Z589 u44 44),Z5124,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6750,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2613,(R (R Z7273 u44 44) u108 108),Z2613,Z2613⟩,Z3508⟩,⟨⟨Z768,(R Z5768 u36 36),Z768,Z768⟩,⟨(R u37 Z1961 37),(R Z6885 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7526,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4284 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6141 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),(R Z7028 u6 6),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3136 121),Z7812,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z429,Z4656,Z429,Z429⟩,⟨Z1508,Z6564,Z1508,Z1508⟩,⟨Z2463,Z7162,Z2463,Z2463⟩,Z3293⟩,⟨⟨Z650,Z5180,Z650,Z650⟩,⟨Z1812,Z6775,Z1812,Z1812⟩,⟨Z2662,Z7312,Z2662,Z2662⟩,Z3572⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5990,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z2000 101),(R Z6911 u6 6),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),Z7558,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4364 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1358,Z6194,Z1358,Z1358⟩,⟨Z2348,Z7049,Z2348,Z2348⟩,⟨Z3178,(R (R Z7831 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z484,(R Z4910 u96 96),Z484,Z484⟩,⟨Z1536,(R (R Z6644 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2551,Z7185,Z2551,Z2551⟩,Z3341⟩,⟨⟨(R u16 Z687 16),(R (R Z5432 u86 86) u96 96),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u37 Z1879 37),(R (R Z6841 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),Z7360,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩,⟨⟨Z898,(R Z6040 u6 6),Z898,Z898⟩,⟨(R u121 Z2093 121),(R Z6948 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,(R (R Z7715 u44 44) u108 108),Z2946,Z2946⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4464,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1394,(R (R Z6266 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2378,(R (R Z7088 u44 44) u108 108),Z2378,Z2378⟩,Z3207⟩,⟨⟨Z512,(R Z5003 u96 96),Z512,Z512⟩,⟨(R u27 Z1572 27),(R Z6727 u6 6),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2581,Z7246,Z2581,Z2581⟩,Z3420⟩,⟨⟨Z724,(R Z5587 u96 96),Z724,Z724⟩,⟨(R u101 Z1899 101),(R (R Z6866 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2790 120),Z7388,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3690⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6075 u6 6) u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2152,(R Z6988 u6 6),Z2152,Z2152⟩,⟨(R u121 Z2978 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,(R Z6084 u6 6),Z992,Z992⟩,⟨(R Z2164 u108 108),(R Z6996 u6 6),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2998,Z7757,Z2998,Z2998⟩⟩,⟨⟨(R u72 Z178 72),Z4504,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u27 Z1399 27),Z6284,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,Z7118,Z2388,Z2388⟩,Z3219⟩,⟨⟨(R u91 Z544 91),(R (R Z5078 u36 36) u84 84),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u16 Z1618 16),Z6734,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2588,Z7253,Z2588,Z2588⟩,Z3447⟩,⟨⟨(R u16 Z729 16),(R Z5607 u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 Z1932 101),Z6872,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2824,Z7395,Z2824,Z2824⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1160 21),Z6107,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2276,(R (R (R Z7017 u6 6) u44 44) u108 108),Z2276,Z2276⟩,⟨(R Z3102 u108 108),Z7789,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4572 u36 36),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1496,(R (R Z6506 u44 44) u108 108),Z1496,Z1496⟩,⟨Z2435,(R (R Z7145 u44 44) u108 108),Z2435,Z2435⟩,Z3271⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5142 u96 96),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1752,Z6760,Z1752,Z1752⟩,⟨Z2627,Z7280,Z2627,Z2627⟩,Z3521⟩,⟨⟨(R Z774 u80 80),(R Z5780 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1972 37),(R Z6895 u6 6),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7543,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4308 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1324,Z6148,Z1324,Z1324⟩,⟨(R u101 Z2316 101),(R Z7033 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R (R Z7819 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4684,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,(R (R Z6604 u44 44) u108 108),Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z7168,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u120 Z3304 120)⟩,⟨⟨Z669,(R Z5276 u36 36),Z669,Z669⟩,⟨Z1845,Z6796,Z1845,Z1845⟩,⟨(R u120 Z2684 120),Z7318,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3579⟩,⟨⟨Z830,Z6005,Z830,Z830⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6918 u6 6),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),Z7691,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4396 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1381 91),Z6210,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,Z7057,Z2356,Z2356⟩,⟨Z3193,Z7838,Z3193,Z3193⟩⟩,⟨⟨Z497,(R Z4953 u86 86),Z497,Z497⟩,⟨(R Z1551 u86 86),Z6678,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2558,(R (R Z7208 u44 44) u108 108),Z2558,Z2558⟩,Z3359⟩,⟨⟨Z705,(R (R Z5443 u86 86) u96 96),Z705,Z705⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6846,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2748 u85 85),Z7374,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3641⟩,⟨⟨Z908,(R Z6060 u6 6),Z908,Z908⟩,⟨Z2117,(R Z6953 u6 6),Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7735,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4128 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1011 u24 24),(R Z6089 u6 6),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2168,(R (R (R Z7002 u6 6) u44 44) u108 108),Z2168,Z2168⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7761,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4520 u96 96),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1404 27),Z6360,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,Z7125,Z2398,Z2398⟩,Z3245⟩,⟨⟨(R u91 Z554 91),(R Z5090 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6742,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2592,(R (R Z7258 u44 44) u108 108),Z2592,Z2592⟩,Z3470⟩,⟨⟨Z739,(R Z5660 u96 96),Z739,Z739⟩,⟨(R u101 Z1938 101),Z6877,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2837 120),Z7516,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4244,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1173 u24 24),Z6128,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2285 37),(R (R (R Z7021 u6 6) u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3110 57),(R (R Z7797 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4596,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1501,Z6514,Z1501,Z1501⟩,⟨Z2443,(R (R Z7155 u44 44) u108 108),Z2443,Z2443⟩,Z3280⟩,⟨⟨Z637,(R Z5150 u36 36),Z637,Z637⟩,⟨Z1762,Z6765,Z1762,Z1762⟩,⟨Z2641,Z7285,Z2641,Z2641⟩,Z3539⟩,⟨⟨(R u16 Z781 16),(R Z5956 u6 6),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 Z1986 101),(R Z6899 u6 6),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 (R u88 Z2903 88) 120),(R (R Z7549 u44 44) u108 108),(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4324 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1344,Z6157,Z1344,Z1344⟩,⟨Z2329,Z7039,Z2329,Z2329⟩,⟨Z3160,(R (R Z7823 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨Z471,Z4704,Z471,Z471⟩,⟨Z1517,(R (R Z6630 u44 44) u108 108),Z1517,Z1517⟩,⟨(R u121 Z2525 121),Z7174,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3319⟩,⟨⟨(R u16 Z674 16),(R (R Z5326 u84 84) u86 86),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1856,Z6804,Z1856,Z1856⟩,⟨Z2700,Z7349,Z2700,Z2700⟩,Z3598⟩,⟨⟨(R u65 Z859 65),Z6018,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u72 Z2055 72),(R Z6924 u6 6),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2939 121),Z7696,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4424,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1385 91),Z6229,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z7063,Z2367,Z2367⟩,⟨Z3198,Z7843,Z3198,Z3198⟩⟩,⟨⟨Z504,(R Z4964 u86 86),Z504,Z504⟩,⟨(R u27 Z1559 27),(R Z6717 u6 6),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2565,Z7213,Z2565,Z2565⟩,Z3386⟩,⟨⟨Z715,(R (R Z5466 u36 36) u86 86),Z715,Z715⟩,⟨(R u101 Z1892 101),Z6855,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7380 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3661⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z6067 u6 6),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2135,(R Z6957 u6 6),Z2135,Z2135⟩,⟨(R u57 Z2955 57),(R (R Z7741 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4150 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z6093 u6 6),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2193 u44 44),(R Z7006 u6 6),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7767,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z300,(R Z4536 u96 96),Z300,Z300⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨Z2415,Z7131,Z2415,Z2415⟩,Z3259⟩,⟨⟨(R u16 Z576 16),Z5115,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6746,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2598,(R (R Z7265 u44 44) u108 108),Z2598,Z2598⟩,Z3489⟩,⟨⟨Z764,(R (R Z5714 u36 36) u96 96),Z764,Z764⟩,⟨Z1957,Z6881,Z1957,Z1957⟩,⟨(R u120 Z2887 120),Z7523,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4272 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6134,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2294 37),(R Z7025 u6 6),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3118 57),(R (R Z7801 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4640,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1505,Z6546,Z1505,Z1505⟩,⟨(R u16 Z2450 16),Z7159,(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z643 u5 5),Z5165,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1787 u36 36),(R (R Z6772 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2649,Z7291,Z2649,Z2649⟩,Z3568⟩,⟨⟨(R u16 Z789 16),Z5968,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1997 101),(R Z6907 u6 6),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2923 57),Z7554,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3786⟩⟩,⟨⟨⟨Z88,(R Z4348 u86 86),Z88,Z88⟩,⟨Z1355,Z6172,Z1355,Z1355⟩,⟨Z2339,(R (R Z7046 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3173,(R (R Z7827 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z480,Z4732,Z480,Z480⟩,⟨Z1526,(R (R Z6638 u44 44) u108 108),Z1526,Z1526⟩,⟨Z2541,Z7182,Z2541,Z2541⟩,Z3327⟩,⟨⟨Z681,(R (R Z5377 u36 36) u84 84),Z681,Z681⟩,⟨Z1867,Z6835,Z1867,Z1867⟩,⟨(R u37 Z2714 37),Z7356,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3615⟩,⟨⟨Z885,(R Z6033 u6 6),Z885,Z885⟩,⟨(R u57 Z2070 57),(R Z6928 u6 6),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2943 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3839⟩⟩,⟨⟨⟨Z141,Z4444,Z141,Z141⟩,⟨(R u91 Z1390 91),Z6252,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z7067,Z2374,Z2374⟩,Z3204⟩,⟨⟨Z509,(R Z4991 u96 96),Z509,Z509⟩,⟨(R u27 Z1566 27),(R (R (R Z6724 u6 6) u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2577,Z7242,Z2577,Z2577⟩,Z3413⟩,⟨⟨(R Z720 u80 80),(R Z5494 u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u101 Z1896 101),(R (R Z6863 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7385,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3668⟩,⟨⟨(R (R Z935 u84 84) u86 86),(R Z6071 u6 6),(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,⟨(R Z2140 u44 44),(R (R (R Z6985 u6 6) u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1102 21),Z6102,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2219 u108 108),(R Z7010 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3076 u44 44),Z7775,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4556 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1476,Z6393,Z1476,Z1476⟩,⟨Z2429,Z7136,Z2429,Z2429⟩,Z3265⟩,⟨⟨(R Z612 u80 80),(R Z5127 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6753,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2616,(R (R Z7274 u44 44) u108 108),Z2616,Z2616⟩,Z3509⟩,⟨⟨Z770,(R Z5771 u36 36),Z770,Z770⟩,⟨(R u37 Z1962 37),(R Z6887 u6 6),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2893 120),Z7528,(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4288 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6142 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),(R Z7029 u6 6),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3137 121),Z7814,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4664,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,Z6570,Z1509,Z1509⟩,⟨Z2464,Z7163,Z2464,Z2464⟩,(R u120 Z3295 120)⟩,⟨⟨Z656,(R Z5210 u86 86),Z656,Z656⟩,⟨Z1813,Z6776,Z1813,Z1813⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7313 u44 44) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3574⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5994,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z2011,(R Z6912 u6 6),Z2011,Z2011⟩,⟨(R u121 Z2931 121),Z7564,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4368 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1377 27),(R (R Z6205 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z7050,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3180,Z7833,Z3180,Z3180⟩⟩,⟨⟨Z485,(R (R Z4941 u84 84) u96 96),Z485,Z485⟩,⟨Z1545,(R (R Z6646 u44 44) u108 108),Z1545,Z1545⟩,⟨Z2552,Z7186,Z2552,Z2552⟩,Z3351⟩,⟨⟨Z690,(R (R Z5433 u36 36) u86 86),Z690,Z690⟩,⟨(R u37 Z1880 37),Z6842,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),Z7361,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩,⟨⟨Z901,(R Z6045 u6 6),Z901,Z901⟩,⟨(R u121 Z2100 121),(R Z6949 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),(R (R Z7716 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4468,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),(R (R Z6267 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,Z7089,Z2379,Z2379⟩,Z3208⟩,⟨⟨(R u27 Z518 27),(R Z5014 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1591 91),(R Z6728 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2583,Z7248,Z2583,Z2583⟩,Z3437⟩,⟨⟨(R u16 Z725 16),(R (R Z5598 u36 36) u96 96),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u101 Z1901 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2804 u86 86),Z7389,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3691⟩,⟨⟨(R u27 Z947 27),(R (R (R Z6076 u6 6) u44 44) u108 108),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z2160,(R Z6989 u6 6),Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,(R Z6085 u6 6),Z1003,Z1003⟩,⟨(R Z2165 u108 108),(R Z6997 u6 6),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7758,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z185 72),Z4508,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1401 27),Z6286,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R (R Z7121 u44 44) u108 108),Z2389,Z2389⟩,Z3231⟩,⟨⟨(R u91 Z546 91),(R Z5080 u84 84),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u16 Z1622 16),Z6737,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2589,Z7254,Z2589,Z2589⟩,Z3449⟩,⟨⟨(R u16 Z732 16),(R Z5612 u36 36),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u101 Z1933 101),Z6873,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2827 u56 56),Z7396,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4212 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1162 21),Z6108,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2278 37),(R (R (R Z7018 u6 6) u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3103 u108 108),Z7790,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4580 u36 36),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1498 u85 85),(R (R Z6507 u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2437,(R (R Z7152 u44 44) u108 108),Z2437,Z2437⟩,Z3274⟩,⟨⟨Z618,(R Z5143 u96 96),Z618,Z618⟩,⟨Z1759,Z6761,Z1759,Z1759⟩,⟨Z2630,Z7281,Z2630,Z2630⟩,Z3524⟩,⟨⟨(R Z775 u80 80),(R Z5787 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1973 37),(R Z6896 u6 6),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2899 120),(R (R Z7546 u44 44) u108 108),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4312 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1329,Z6149,Z1329,Z1329⟩,⟨(R u101 Z2317 101),(R Z7034 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3149 121),(R (R Z7820 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨Z1514,Z6614,Z1514,Z1514⟩,⟨(R u121 Z2516 121),Z7169,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u120 Z3307 120)⟩,⟨⟨Z670,(R (R (R Z5313 u84 84) u86 86) u87 87),Z670,Z670⟩,⟨Z1847,(R (R Z6799 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u120 Z2685 120),Z7343,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3589⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6006,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6921 u6 6),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2936 121),Z7693,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4400 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1382 91),Z6214,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,Z7058,Z2358,Z2358⟩,⟨Z3194,Z7839,Z3194,Z3194⟩⟩,⟨⟨Z498,(R Z4954 u86 86),Z498,Z498⟩,⟨(R (R Z1552 u86 86) u96 96),Z6701,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2560,Z7209,Z2560,Z2560⟩,Z3382⟩,⟨⟨Z706,(R (R Z5444 u36 36) u86 86),Z706,Z706⟩,⟨(R u101 Z1889 101),Z6847,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,(R (R Z7377 u44 44) u108 108),Z2753,Z2753⟩,Z3642⟩,⟨⟨Z918,(R Z6062 u6 6),Z918,Z918⟩,⟨Z2122,(R Z6954 u6 6),Z2122,Z2122⟩,⟨(R u57 Z2952 57),Z7737,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4140,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1044 21),(R Z6090 u6 6),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2169 u108 108),(R Z7003 u6 6),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7763,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4524 u96 96),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1423 91),Z6362,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z7126,Z2404,Z2404⟩,Z3251⟩,⟨⟨(R u91 Z557 91),(R (R Z5091 u86 86) u96 96),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6743,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2593,Z7262,Z2593,Z2593⟩,Z3471⟩,⟨⟨Z750,(R Z5671 u36 36),Z750,Z750⟩,⟨(R u101 Z1939 101),Z6878,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2843,Z7517,Z2843,Z2843⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6129,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),(R Z7022 u6 6),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3111 57),(R (R Z7798 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4600,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1502,Z6521,Z1502,Z1502⟩,⟨(R u16 Z2444 16),(R (R Z7156 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3283⟩,⟨⟨(R Z639 u5 5),(R Z5151 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1763,Z6768,Z1763,Z1763⟩,⟨Z2642,Z7287,Z2642,Z2642⟩,Z3563⟩,⟨⟨(R u16 Z783 16),Z5958,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1987 101),(R Z6901 u6 6),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 (R u88 Z2904 88) 120),(R (R Z7550 u44 44) u108 108),(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4328 u86 86) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1347,Z6159,Z1347,Z1347⟩,⟨Z2330,Z7042,Z2330,Z2330⟩,⟨Z3166,(R (R Z7824 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z472,Z4708,Z472,Z472⟩,⟨Z1518,(R (R Z6631 u44 44) u108 108),Z1518,Z1518⟩,⟨(R u121 Z2529 121),Z7177,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3320⟩,⟨⟨(R u16 Z675 16),(R (R (R Z5363 u36 36) u84 84) u96 96),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1860,Z6829,Z1860,Z1860⟩,⟨(R u37 Z2703 37),Z7350,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3599⟩,⟨⟨(R u65 Z866 65),Z6020,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u120 (R u72 Z2056 72) 120),(R (R (R Z6925 u6 6) u44 44) u108 108),(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u121 Z2940 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4428 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1387 91),Z6231,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z7064,Z2368,Z2368⟩,⟨Z3201,Z7844,Z3201,Z3201⟩⟩,⟨⟨Z506,(R (R Z4969 u36 36) u87 87),Z506,Z506⟩,⟨(R u27 Z1560 27),(R Z6720 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2570,Z7214,Z2570,Z2570⟩,Z3390⟩,⟨⟨Z716,(R (R Z5468 u36 36) u86 86),Z716,Z716⟩,⟨(R u101 Z1893 101),(R (R Z6856 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7381 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3663⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z6068 u6 6),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2136,(R Z6958 u6 6),Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z7742,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z6095 u6 6),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2207,(R Z7007 u6 6),Z2207,Z2207⟩,⟨Z3052,(R (R Z7769 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4544 u96 96),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1449 21),Z6372,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2417,Z7133,Z2417,Z2417⟩,Z3260⟩,⟨⟨(R u16 Z577 16),(R Z5116 u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1712,Z6747,Z1712,Z1712⟩,⟨Z2600,Z7271,Z2600,Z2600⟩,Z3495⟩,⟨⟨Z765,(R (R Z5716 u36 36) u96 96),Z765,Z765⟩,⟨(R u37 Z1959 37),Z6882,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R u88 Z2889 88) 120),(R (R Z7524 u44 44) u108 108),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4276 u36 36) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6136,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),(R Z7026 u6 6),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3124 57),(R (R Z7802 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u1 Z415 1),Z4644,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1506,Z6550,Z1506,Z1506⟩,⟨(R u16 Z2451 16),Z7160,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3291⟩,⟨⟨Z645,Z5172,Z645,Z645⟩,⟨(R Z1788 u36 36),Z6773,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2651,Z7309,Z2651,Z2651⟩,Z3569⟩,⟨⟨(R u16 Z793 16),Z5974,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 Z1998 101),(R Z6909 u6 6),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2926 57),Z7555,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4352 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,Z6178,Z1356,Z1356⟩,⟨Z2341,Z7047,Z2341,Z2341⟩,⟨Z3174,(R (R Z7828 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z481,(R Z4906 u86 86),Z481,Z481⟩,⟨Z1532,(R (R Z6639 u44 44) u108 108),Z1532,Z1532⟩,⟨Z2547,Z7183,Z2547,Z2547⟩,Z3337⟩,⟨⟨(R u16 Z683 16),(R (R Z5379 u36 36) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1869 u108 108),Z6836,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7358,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩,⟨⟨Z894,(R Z6036 u6 6),Z894,Z894⟩,⟨(R u57 Z2076 57),(R Z6929 u6 6),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2944 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3840⟩⟩,⟨⟨⟨Z149,Z4448,Z149,Z149⟩,⟨(R u91 Z1392 91),Z6254,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z7084,Z2376,Z2376⟩,Z3205⟩,⟨⟨Z510,(R Z4992 u36 36),Z510,Z510⟩,⟨(R u27 Z1570 27),(R Z6725 u6 6),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2579,Z7244,Z2579,Z2579⟩,Z3417⟩,⟨⟨(R Z721 u80 80),(R Z5496 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u101 Z1897 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2781 120),Z7386,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3670⟩,⟨⟨Z936,(R (R (R Z6073 u6 6) u44 44) u108 108),Z936,Z936⟩,⟨Z2148,(R Z6986 u6 6),Z2148,Z2148⟩,⟨(R u121 Z2976 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4168,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),Z6103,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2220 u108 108),(R Z7011 u6 6),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3099 u108 108),(R (R Z7776 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4560 u36 36),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1483,Z6395,Z1483,Z1483⟩,⟨Z2430,(R (R Z7138 u44 44) u108 108),Z2430,Z2430⟩,Z3267⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5138 u36 36) u96 96),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1737 u38 38),(R (R Z6757 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2621,(R (R Z7275 u44 44) u108 108),Z2621,Z2621⟩,Z3512⟩,⟨⟨(R Z771 u80 80),(R Z5773 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1969 37),(R Z6890 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u88 Z2894 88) 120),Z7529,(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4292 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,(R (R Z6143 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u101 Z2310 101),(R Z7030 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3138 121),Z7816,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4668,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,Z6590,Z1510,Z1510⟩,⟨(R Z2485 u80 80),Z7164,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u120 Z3298 120)⟩,⟨⟨Z665,Z5235,Z665,Z665⟩,⟨Z1814,Z6777,Z1814,Z1814⟩,⟨(R u120 Z2674 120),Z7314,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3575⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5998,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6913 u6 6),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),Z7565,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4376 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1378 91),(R (R Z6206 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z7051,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3181,Z7834,Z3181,Z3181⟩⟩,⟨⟨Z488,(R Z4945 u84 84),Z488,Z488⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6652 u44 44) u108 108),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2553,Z7187,Z2553,Z2553⟩,Z3352⟩,⟨⟨Z702,(R Z5436 u86 86),Z702,Z702⟩,⟨(R u37 Z1882 37),Z6843,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),(R (R Z7363 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩,⟨⟨Z904,(R Z6047 u6 6),Z904,Z904⟩,⟨(R u121 Z2102 121),(R Z6950 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),(R (R Z7717 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3859⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4472 u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z1396 27),Z6270,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,Z7090,Z2380,Z2380⟩,Z3209⟩,⟨⟨(R u27 Z522 27),(R Z5019 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1592 91),(R Z6729 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,(R (R Z7250 u44 44) u108 108),Z2584,Z2584⟩,Z3441⟩,⟨⟨(R u16 Z726 16),(R Z5601 u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u101 Z1902 101),Z6869,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,Z7390,Z2806,Z2806⟩,Z3692⟩,⟨⟨(R u27 Z954 27),(R Z6077 u6 6),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2161,(R Z6992 u6 6),Z2161,Z2161⟩,⟨(R u121 Z2980 121),Z7754,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4080 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26542 ok26542)
