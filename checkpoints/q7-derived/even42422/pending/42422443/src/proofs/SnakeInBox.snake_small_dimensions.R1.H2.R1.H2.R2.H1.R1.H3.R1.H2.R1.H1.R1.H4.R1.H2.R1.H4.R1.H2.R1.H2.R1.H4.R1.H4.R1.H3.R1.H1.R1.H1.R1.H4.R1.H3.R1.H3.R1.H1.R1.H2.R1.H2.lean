import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s15892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 103362683519036) (lf 155653) (lf 155653)) (lf 11953868501719538221060) (lf 70927023726687) (lf 135805658841168)) (node (lf 14832345243) (lf 16644833492) (lf 3195205) (lf 76974404452364)) (node (lf 15906250925) (lf 7181492323) (lf 6346391615862070296604) (lf 6493974574551758274586)) (node (lf 12819341499) (lf 16175194289) (lf 98418102239246) (lf 8707745996286051516448))) (node (node (node (lf 148436083138570) (lf 990899676335620164) (lf 148436083138570) (lf 148436083138570)) (lf 1794255) (lf 14167680482238421467232) (lf 5903651734897633214476)) (node (lf 18144022421519) (lf 16846119067) (lf 3408215) (lf 84667093172238)) (node (lf 61026049777679) (lf 1892455) (lf 138546787188776) (lf 792718205402873882)) (node (lf 35738221977629) (lf 16712114389) (lf 806241101060374560) (lf 990879887542419488))) (node (node (node (lf 5838675991) (lf 1062957272789778500) (lf 5838675991) (lf 5838675991)) (lf 184724396580936) (lf 3293455) (lf 8707583855704349605900)) (node (lf 10625756967207516209176) (lf 9298167940976408625308) (lf 3178861) (lf 990888681219162126)) (node (lf 483379) (lf 15906726115) (lf 1135039060378615872) (lf 999883785980395546)) (node (lf 8523341855) (lf 2039993) (lf 1062947930162167856) (lf 8707746005082144538672))) (node (node (node (lf 18143888236557) (lf 1071977664975962192) (lf 18143888236557) (lf 18143888236557)) (lf 16443416773) (lf 3178801) (lf 8191201122429109239820)) (node (lf 162731479343142) (lf 53332690051105) (lf 3187075) (lf 1062957271447273486)) (node (lf 1515699) (lf 132507057823917) (lf 846775145632071692) (lf 792721500716531744)) (node (lf 106115691421873) (lf 70926889492573) (lf 135802840023108) (lf 8781650074967428808752)))) (node (node (node (node (lf 106507) (lf 1071960072789819452) (lf 106507) (lf 106507)) (lf 15302492357) (lf 140203773386943) (lf 693631310173945868)) (node (lf 12684894365) (lf 8255152219) (lf 3227975) (lf 1071933684510752780)) (node (lf 12684992653) (lf 64328745918533) (lf 8264952078723155656732) (lf 720660608143589402)) (node (lf 12819325083) (lf 2056437) (lf 135802839924750) (lf 999887084515278880))) (node (node (node (lf 1450125) (lf 107760730030148) (lf 1450125) (lf 1450125)) (lf 14832738501) (lf 3326211) (lf 693631313126834188)) (node (lf 105014166282395) (lf 53332555767837) (lf 3178845) (lf 846764694902669326)) (node (lf 16040583343) (lf 135255904018658) (lf 9371729710346070769708) (lf 8117414153830718210074)) (node (lf 95509714830349899919622172) (lf 9298276040562678857908) (lf 135800424022048) (lf 7231970450385677025328))) (node (node (node (lf 1261038684137005078) (lf 8590590022) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 119861130461395) (lf 3490073) (lf 7231916387398939181068)) (node (lf 12953329821) (lf 12913153249393756520478) (lf 3342701) (lf 882808885621522446)) (node (lf 1532083) (lf 16846282987) (lf 1117024664016584800) (lf 999883785980477466)) (node (lf 12819325103) (lf 8523833403) (lf 103366106071100) (lf 990888681219342384))) (node (node (node (lf 51129237069837) (lf 122054381387856) (lf 51129237069837) (lf 51129237069837)) (lf 14832804037) (lf 3391797) (lf 882782497476739084)) (node (lf 15704899756) (lf 70925010313297) (lf 3359103) (lf 129749620408334)) (node (lf 135252682408114) (lf 9298240007367613317292) (lf 98415686582284) (lf 792721503937757216)) (node (lf 106115557105825) (lf 114852675792889672658288700) (lf 107764153057348) (lf 882808885755805756)))) (node (node (node (node (lf 1206980094170578948) (lf 8781641074365243818044) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1468229558448218178) (lf 70927023841401) (lf 882782497342078988)) (node (lf 14832345229) (lf 14967087323) (lf 3342667) (lf 990868892426141708)) (node (lf 15906250925) (lf 15369789637) (lf 1080969474154692636) (lf 720660611364814874)) (node (lf 9224227824150620029082) (lf 2056419) (lf 129749620252686) (lf 990879885126402080))) (node (node (node (lf 1812127763) (lf 1071964470836330564) (lf 1812127763) (lf 1812127763)) (lf 14832738445) (lf 3244301) (lf 8781343810401557757964)) (node (lf 122056529404058) (lf 12839492374438441861148) (lf 3162463) (lf 990879885126008846)) (node (lf 1369121227842879528) (lf 16644964582) (lf 9298023798844391161900) (lf 846761400931418138)) (node (lf 139100906021045) (lf 974935) (lf 1112518861070893088) (lf 8191201142220318539824))) (node (node (node (lf 85232590831888008332066826) (lf 120954869743686) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14832804051) (lf 3359007) (lf 8191147079233580695564)) (node (lf 15369412781) (lf 9371954918371161194702) (lf 3342703) (lf 999902477677985806)) (node (lf 12685090997) (lf 1941613) (lf 1135043461646352504) (lf 8707854079378573721626)) (node (lf 1581121) (lf 16980598971) (lf 103362079621180) (lf 96765613752368))) (node (node (node (lf 51131384602653) (lf 8707863122861712195676) (lf 51131384602653) (lf 51131384602653)) (lf 12618104422856248573974) (lf 3178813) (lf 8707745985290935238668)) (node (lf 1417261) (lf 12987084341976450695200) (lf 3309953) (lf 122052099571726)) (node (lf 4362543129) (lf 1648386740300103782) (lf 1062947927746248716) (lf 8117414157129253093408)) (node (lf 869299194305052832) (lf 139104127525053) (lf 12013535302) (lf 8707746011679214305340)))) (node (node (node (node (lf 11611119757) (lf 999902479959965756) (lf 11611119757) (lf 11611119757)) (lf 1486246157188874250) (lf 70927023808577) (lf 999876089398542348)) (node (lf 1302559) (lf 14967070931) (lf 3260753) (lf 1062926486464200716)) (node (lf 130304812884109) (lf 16443547845) (lf 1080958479172468766) (lf 792718202181648410)) (node (lf 68723839311931) (lf 8121131061) (lf 792718200235491354) (lf 87969520812064))) (node (node (node (lf 1736884) (lf 990899678751719492) (lf 1736884) (lf 1736884)) (lf 184724396580936) (lf 3162383) (lf 7231844329804901122060)) (node (lf 35736342749209) (lf 8265136760400524181660) (lf 3318163) (lf 846773490995822606)) (node (lf 16174686381) (lf 7315742819) (lf 8265006138411358617658) (lf 8707745992987516633114)) (node (lf 4362592315) (lf 2023639) (lf 98418102501424) (lf 882802288686039088))) (node (node (node (lf 119857371906203) (lf 129750962896966) (lf 119857371906203) (lf 119857371906203)) (lf 14295916741) (lf 3277089) (lf 7231970430594467725324)) (node (lf 15302295724) (lf 9371954918370892693662) (lf 3252619) (lf 107756837699598)) (node (lf 16443220149) (lf 1639378441399517228) (lf 792710503654096908) (lf 8781713113267584204826)) (node (lf 70922862567457) (lf 9372081034554964132026) (lf 1112519962461585468) (lf 1071953475720052784))) (node (node (node (lf 103914654638235) (lf 1062970466929311836) (lf 103914654638235) (lf 103914654638235)) (lf 15034138836) (lf 3440961) (lf 990868890010042380)) (node (lf 59927477723149) (lf 15101304993) (lf 131951864545304) (lf 1062970465587003406)) (node (lf 12953526453) (lf 8855513644349823500462) (lf 1112519959240359948) (lf 846764699466301472)) (node (lf 55531042054213) (lf 1139548160517701820) (lf 135804584968272) (lf 990895278289109052))))) (node (node (node (node (node (lf 548869) (lf 990895278289190972) (lf 548869) (lf 548869)) (lf 11953940559313576148996) (lf 115457138711704186634747966) (lf 12013535312)) (node (lf 103914386186381) (lf 1794139) (lf 3227973) (lf 990868890010124300)) (node (lf 1548461) (lf 15504023779) (lf 7084261378811794538524) (lf 6936696432321592819738)) (node (lf 105016045559963) (lf 16175177905) (lf 103366105989134) (lf 8781532972581023940640))) (node (node (node (lf 148437156880394) (lf 999906875724578884) (lf 148437156880394) (lf 148437156880394)) (lf 1925327) (lf 14167680482238421270592) (lf 6493947545257412608012)) (node (lf 52229017165839) (lf 1810525) (lf 3424599) (lf 84667764260878)) (node (lf 61027123585039) (lf 61029808365639) (lf 139646433034280) (lf 7231970438291049119770)) (node (lf 68723839311901) (lf 16980549813) (lf 846775146974248992) (lf 8707863089876363362336))) (node (node (node (lf 5838725143) (lf 1071964472044535876) (lf 5838725143) (lf 5838725143)) (lf 5839167571) (lf 3326223) (lf 8781370831999322030092)) (node (lf 10805829789) (lf 1826911) (lf 3195245) (lf 1062946276330831886)) (node (lf 417827) (lf 16846266603) (lf 1144046259633373248) (lf 1062934181703106586)) (node (lf 12953575611) (lf 2056315) (lf 98418102894640) (lf 8781532981377116962864))) (node (node (node (lf 33537319477275) (lf 120954869743696) (lf 33537319477275) (lf 33537319477275)) (lf 1745093) (lf 3211569) (lf 8707709956493916209164)) (node (lf 1333096279248805926) (lf 70925010329681) (lf 3219847) (lf 1071964470836232206)) (node (lf 1564857) (lf 9298240007368016167084) (lf 1112496869495832588) (lf 8117360113933724549152)) (node (lf 106115691421857) (lf 70926889492541) (lf 1112510067393658948) (lf 999895882890199088)))) (node (node (node (node (lf 122891) (lf 103362683600956) (lf 122891) (lf 122891)) (lf 15302557893) (lf 1148555360443678910) (lf 720652908340822028)) (node (lf 14832378013) (lf 6241869851) (lf 3162443) (lf 76974404534284)) (node (lf 15906349229) (lf 15906676963) (lf 8264979100320919928860) (lf 8117288053041151606810)) (node (lf 16845889723) (lf 2007267) (lf 16576462862) (lf 1062937480237989920))) (node (node (node (lf 11879587981) (lf 990899676335702084) (lf 11879587981) (lf 11879587981)) (lf 15906480325) (lf 3514795) (lf 693631313797922828)) (node (lf 122606352326811) (lf 68725987057693) (lf 3195229) (lf 882793492458504206)) (node (lf 130854635831471) (lf 16712081637) (lf 8264952087519248678956) (lf 8191201130125690634266)) (node (lf 95509714830349899516968988) (lf 991351) (lf 98417028759584) (lf 846773491667009584))) (node (node (node (lf 153935386189846) (lf 999920069864292422) (lf 153935386189846) (lf 153935386189846)) (lf 1744981) (lf 3522841) (lf 792710504929165324)) (node (lf 15100813469) (lf 12913288357932669026334) (lf 3162479) (lf 103358791122958)) (node (lf 1482805) (lf 1958123) (lf 1135039062526099552) (lf 1062934181703188506)) (node (lf 12819325087) (lf 8255266875) (lf 135802303070268) (lf 999895880608301104))) (node (node (node (lf 51131384569883) (lf 1071986461069115472) (lf 51131384569883) (lf 51131384569883)) (lf 16443416773) (lf 3473717) (lf 882782498147827724)) (node (lf 128655344124076) (lf 53332555735073) (lf 3383707) (lf 130849266253838)) (node (lf 3825639465) (lf 1957999) (lf 76973800554508) (lf 7231970441589584003104)) (node (lf 7121298999747529801888) (lf 139105067180253) (lf 135804450734150) (lf 882808886426894396)))) (node (node (node (node (lf 1206988890263601156) (lf 990895280705208380) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1468229559387742274) (lf 70927023841377) (lf 76970511679500)) (node (lf 14832607389) (lf 14832853203) (lf 3178833) (lf 8707863078881247084556)) (node (lf 130304812916909) (lf 16443613413) (lf 9298023790048298139676) (lf 6936768489915630878746)) (node (lf 35738222026805) (lf 2056371) (lf 129754385448974) (lf 999887084515360800))) (node (node (node (lf 14295670941) (lf 107760730112068) (lf 14295670941) (lf 14295670941)) (lf 15906480269) (lf 3260685) (lf 693631317019148300)) (node (lf 122058542678175) (lf 12839492372788973043740) (lf 3211615) (lf 1062937480237678606)) (node (lf 1369129474381430828) (lf 16644964580) (lf 1080987067414741036) (lf 882790194058133530)) (node (lf 139101174472877) (lf 2040055) (lf 846775148047990832) (lf 8707709976285125509168))) (node (node (node (lf 85232590957989897477251082) (lf 1062971565098647622) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 14295916741) (lf 3440927) (lf 8707655913298387664908)) (node (lf 1474732) (lf 8265145767599913156766) (lf 3482023) (lf 1062952873400696846)) (node (lf 1515701) (lf 68726792478821) (lf 1144050660901109880) (lf 8781641055673546145818)) (node (lf 35738356260913) (lf 17114816699) (lf 135802303152188) (lf 990888681219424304))) (node (node (node (lf 51131384569869) (lf 8781650099156684619868) (lf 51131384569869) (lf 51131384569869)) (lf 14967038163) (lf 3195197) (lf 8781532961585907662860)) (node (lf 33538393350157) (lf 15101321437) (lf 123151745310760) (lf 129749620490254)) (node (lf 3825541145) (lf 1648378493627318318) (lf 1112518859728715788) (lf 8191201133424225517600)) (node (lf 869298094524989600) (lf 1139548161054703836) (lf 16576938054) (lf 8781532987974186729532)))) (node (node (node (node (lf 13758603405) (lf 8781713131959281877052) (lf 13758603405) (lf 13758603405)) (lf 1695949) (lf 70927023611969) (lf 1062926485121253388)) (node (lf 18144022454295) (lf 16846151899) (lf 3293521) (lf 1071933685718958092)) (node (lf 1433647) (lf 2007269) (lf 8265006123018195828766) (lf 8117360110635189665818)) (node (lf 33539064504365) (lf 8389566565) (lf 806241100657721370) (lf 8191345248612301635616))) (node (node (node (lf 14228553884) (lf 8707863109667572662340) (lf 14228553884) (lf 14228553884)) (lf 184724396580936) (lf 3211535) (lf 720652910891106316)) (node (lf 53330676293661) (lf 9298167940976811344028) (lf 3342687) (lf 882802288551657486)) (node (lf 16174817457) (lf 8255283307) (lf 1080987068756918336) (lf 8781532969282489057306)) (node (lf 4362592303) (lf 2039929) (lf 135801497845808) (lf 882802289357127728))) (node (node (node (lf 119859250954395) (lf 130850474541126) (lf 119859250954395) (lf 119859250954395)) (lf 14832804037) (lf 3326241) (lf 846753700457709580)) (node (lf 15302295724) (lf 1843297) (lf 3449251) (lf 107757508788238)) (node (lf 2007221) (lf 13429788191944845590572) (lf 806241099718197260) (lf 6936768493214165762080)) (node (lf 70922862469153) (lf 2072701) (lf 103366106546236) (lf 96765613834288))) (node (node (node (lf 121506840682651) (lf 1071977666184069212) (lf 121506840682651) (lf 121506840682651)) (lf 136354475983060) (lf 3522881) (lf 999876089399001100)) (node (lf 1450157) (lf 123709958095008) (lf 131952938418200) (lf 1071977664975962126)) (node (lf 16711622837) (lf 9372026984762365821102) (lf 98415686975500) (lf 882793492593016864)) (node (lf 55530236715013) (lf 9335178535360133824700) (lf 129754385449040) (lf 999902477678067772))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 999902477678149692) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 11953940565910645915652) (lf 115457138711701987074490430) (lf 16576938064)) (node (lf 121506572230797) (lf 6376104027) (lf 3342661) (lf 999876089399083020)) (node (lf 1417357) (lf 128658297356515) (lf 1080958479038251036) (lf 7231844337501482516506)) (node (lf 12685107355) (lf 132507124990128) (lf 135802302988302) (lf 882793496485330976))) (node (node (node (lf 1215997190170861578) (lf 1062957271447289924) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 1925339) (lf 14167680481138641207360) (lf 6936669403027247153164)) (node (lf 52228882915343) (lf 68725987057755) (lf 3473751) (lf 1062934181702746126)) (node (lf 12819243183) (lf 13208400242012121219110) (lf 9150368781461153497132) (lf 846761397039104026)) (node (lf 95509714830349899919687724) (lf 16443547829) (lf 1112492472791433248) (lf 999887086797176864))) (node (node (node (lf 1261038684137005078) (lf 120952453726278) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 6107619411) (lf 3375385) (lf 720652914783420428)) (node (lf 12953329823) (lf 53332690001951) (lf 3260781) (lf 1071953475719790606)) (node (lf 417811) (lf 1941739) (lf 138554572243016) (lf 84670985846810)) (node (lf 12953575599) (lf 8389615675) (lf 882808893070671932) (lf 882802292578353200))) (node (node (node (lf 51129505521691) (lf 1062971565098647632) (lf 51129505521691) (lf 51129505521691)) (lf 2007253) (lf 3309873) (lf 8781496932788888633356)) (node (lf 162731479400489) (lf 53332689952801) (lf 3416479) (lf 107760730013710)) (node (lf 1564851) (lf 8855504637150434525356) (lf 135799081844748) (lf 8707655924293503942688)) (node (lf 106115557171377) (lf 70926889361469) (lf 1062957276212330564) (lf 8781713125362212110384)))) (node (node (node (node (lf 221195) (lf 8191345264005464424508) (lf 221195) (lf 221195)) (lf 125358554316997) (lf 1148555360443547838) (lf 792710503452491788)) (node (lf 121508719763613) (lf 6376087579) (lf 3195211) (lf 8707854071681992327180)) (node (lf 15906218125) (lf 15369789637) (lf 864776895194464284) (lf 8707583863400931000346)) (node (lf 138001528610971) (lf 2056439) (lf 12013142030) (lf 1071944679626948640))) (node (node (node (lf 1450145) (lf 999906875724660804) (lf 1450145) (lf 1450145)) (lf 13758931085) (lf 3178765) (lf 8117261023746805940236)) (node (lf 122608365609119) (lf 12839492374438441861204) (lf 3277149) (lf 87965628104718)) (node (lf 1450033) (lf 16108011748) (lf 8264979109117012951084) (lf 8707709964190497603610)) (node (lf 106115557187765) (lf 1040503) (lf 135800424103968) (lf 846773492338098224))) (node (node (node (lf 153935386247193) (lf 1062970465587003462) (lf 153935386247193) (lf 153935386247193)) (lf 51132995625029) (lf 3195163) (lf 792710505600253964)) (node (lf 15101075617) (lf 140202699612375) (lf 3285391) (lf 103359462211598)) (node (lf 1387172460663054386) (lf 1925347) (lf 1144046261780856928) (lf 1071941381092147226)) (node (lf 17114325179) (lf 8255135803) (lf 103359462211635) (lf 1062946276331012144))) (node (node (node (lf 33537319477261) (lf 129750962896976) (lf 33537319477261) (lf 33537319477261)) (lf 1761367) (lf 3359035) (lf 8117450174931155845132)) (node (lf 15704998060) (lf 70925010313249) (lf 3539327) (lf 8590508046)) (node (lf 3825639449) (lf 61030076833839) (lf 135799081926668) (lf 846764695573987360)) (node (lf 869299194305118384) (lf 139105067180221) (lf 135804584968262) (lf 8117450201319434911804)))) (node (node (node (node (lf 1206988891270258698) (lf 8707863105269526151228) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 44535120453701) (lf 70927023841345) (lf 76971182768140)) (node (lf 121508719730829) (lf 16846135515) (lf 3211601) (lf 8781650055176219508748)) (node (lf 12684992653) (lf 15906676933) (lf 1135039057962696732) (lf 7231916395095520575514)) (node (lf 35738222026797) (lf 9224480056518695862450) (lf 129750358917134) (lf 1062937480238071840))) (node (node (node (lf 1474716) (lf 8707854102468317904964) (lf 1474716) (lf 1474716)) (lf 1062970472097415308) (lf 3293453) (lf 6493974566855176880140)) (node (lf 1318945) (lf 12839492374438441811996) (lf 3277151) (lf 1071944679626637326)) (node (lf 1369129474381414440) (lf 1925227) (lf 8264979113515059462196) (lf 882790194729222170)) (node (lf 139100905971885) (lf 2089207) (lf 882803945067020336) (lf 8781496952580097933360))) (node (node (node (lf 85232590957988797898440714) (lf 122054381387846) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1745107) (lf 3178785) (lf 8781442889593360089100)) (node (lf 1867948) (lf 9371954918371161194654) (lf 3391859) (lf 1071960072789655566)) (node (lf 1548469) (lf 1639378441399517284) (lf 1144052859924365436) (lf 990876589007536154)) (node (lf 35738221944865) (lf 16846250171) (lf 1062952878165819452) (lf 999895880608383024))) (node (node (node (lf 10805813403) (lf 999920072146010204) (lf 10805813403) (lf 10805813403)) (lf 135254830145746) (lf 3309885) (lf 882782501369053196)) (node (lf 59927477755949) (lf 123710025212065) (lf 138554572242955) (lf 130849266335758)) (node (lf 8120639529) (lf 1648386740300103726) (lf 1071933684510515212) (lf 8707709967489032486944)) (node (lf 565315) (lf 1139548161054703804) (lf 120958292295760) (lf 882808889648119868)))) (node (node (node (node (lf 13758734477) (lf 1062952874743267388) (lf 13758734477) (lf 13758734477)) (lf 1794253) (lf 70926889590849) (lf 1071933684510212108)) (node (lf 18144022454287) (lf 14967070875) (lf 3342673) (lf 720660604922314766)) (node (lf 26941189316623) (lf 1876165) (lf 1135039058096914462) (lf 8707655920994969059354)) (node (lf 33539064504349) (lf 7852564565) (lf 98416626106394) (lf 8707854082677108604960))) (node (node (node (lf 14228553884) (lf 999906878006476868) (lf 14228553884) (lf 14228553884)) (lf 22549241928) (lf 3244303) (lf 720652911562194956)) (node (lf 10625756950164884652056) (lf 9298167940976811278492) (lf 3539297) (lf 96761721257998)) (node (lf 1080969475564880044) (lf 7449960547) (lf 9298167925027583557696) (lf 882790197950447642)) (node (lf 8523358271) (lf 1693419988264583224) (lf 990890336124108848) (lf 8117450194722365145136))) (node (node (node (lf 119859250970779) (lf 999920069864292432) (lf 119859250970779) (lf 119859250970779)) (lf 16443482325) (lf 3424553) (lf 846753701128798220)) (node (lf 3154452519) (lf 53332690051153) (lf 3473785) (lf 990899676335603726)) (node (lf 466983) (lf 1639378441399468076) (lf 1112485874379390988) (lf 7231916398394055458848)) (node (lf 96718788228421268288241696) (lf 70926889607261) (lf 135802303545404) (lf 8707854091473201627184))) (node (node (node (lf 10537361549) (lf 8781713150650979549278) (lf 10537361549) (lf 10537361549)) (lf 16644751572) (lf 3547567) (lf 1062926485121712140)) (node (lf 12685025453) (lf 1859683) (lf 138546787188760) (lf 1062971565098647566)) (node (lf 1531963) (lf 9372022478413690945710) (lf 98417028366350) (lf 882793493264105504)) (node (lf 55531042021381) (lf 1139544861982818492) (lf 135805524607056) (lf 1062952873400778812))))) (node (node (node (node (node (lf 4630618117) (lf 1062952873400860732) (lf 4630618117) (lf 4630618117)) (lf 14228750533) (lf 140204578824415) (lf 1071986465699643500)) (node (lf 10805813389) (lf 6241869907) (lf 3162439) (lf 1062926485121794060)) (node (lf 1941677) (lf 1876069) (lf 9297933718055750565916) (lf 720660607472500762)) (node (lf 138001394393243) (lf 111830139851395718072385586) (lf 107764152565774) (lf 990879885126320160))) (node (node (node (lf 1319053) (lf 1071964470836248644) (lf 1319053) (lf 1319053)) (lf 128657491869900) (lf 3252619) (lf 7231817308207136849932)) (node (lf 86441664369572614550798358) (lf 68725718605853) (lf 3391835) (lf 792721498568917006)) (node (lf 16040468655) (lf 16040911075) (lf 9297942734051098345516) (lf 846761397710192666)) (node (lf 95509714830349899919687708) (lf 16443416757) (lf 1112496870838009888) (lf 8781713116566119088160))) (node (node (node (lf 153933775577110) (lf 122052099571782) (lf 153933775577110) (lf 153933775577110)) (lf 14698586323) (lf 3408153) (lf 6936768482219049484300)) (node (lf 15100813471) (lf 69825364418591) (lf 3309933) (lf 96765613572110)) (node (lf 1482931) (lf 16040943843) (lf 1135039061855010902) (lf 990876586591518746)) (node (lf 12953575583) (lf 8523833435) (lf 1112496872717058108) (lf 96762392526896))) (node (node (node (lf 33537051025421) (lf 1071978764487606352) (lf 33537051025421) (lf 33537051025421)) (lf 134705007206597) (lf 3326257) (lf 846753704350023692)) (node (lf 12483674284) (lf 70925010329633) (lf 3539325) (lf 120952453644302)) (node (lf 2023615) (lf 9298240007368015970476) (lf 76971183071244) (lf 8781442900588476366880)) (node (lf 106115557171361) (lf 68726792364093) (lf 1112518863486812228) (lf 1062946277673500720)))) (node (node (node (node (lf 1155085) (lf 8707854098070271393852) (lf 1155085) (lf 1155085)) (lf 1468220762355195970) (lf 9408965512754617893054) (lf 846753699786244108)) (node (lf 12684861581) (lf 104576584825608357357961242) (lf 3293515) (lf 8781641047976964751372)) (node (lf 12685025453) (lf 1876195) (lf 8265006121918684200988) (lf 8781370839695903424538)) (node (lf 16845856923) (lf 2023651) (lf 16576544782) (lf 87969520730144))) (node (node (node (lf 11812470924) (lf 1062957271447371844) (lf 11812470924) (lf 11812470924)) (lf 15906611405) (lf 3195149) (lf 8707556834106585333772)) (node (lf 122608365592731) (lf 12839366271999406669852) (lf 3342685) (lf 87966299193358)) (node (lf 35737416622121) (lf 16644882660) (lf 8265006130714777223212) (lf 8781496940485470027802)) (node (lf 103916399665309) (lf 974951) (lf 1062947929088426016) (lf 8117414165925346115632))) (node (node (node (lf 1269787) (lf 1071977664975962182) (lf 1269787) (lf 1269787)) (lf 64327672045637) (lf 3277083) (lf 8117360102938608271372)) (node (lf 1008911880453079196) (lf 140202699579599) (lf 3309935) (lf 990895278289027086)) (node (lf 12685090997) (lf 2056427) (lf 9372081019704308629600) (lf 84670985928730)) (node (lf 12819226783) (lf 17114833147) (lf 103366106153020) (lf 1071953475719970864))) (node (node (node (lf 51129505521677) (lf 130850474541136) (lf 51129505521677) (lf 51129505521677)) (lf 12618104422856248672278) (lf 3522875) (lf 8191237151226128269324)) (node (lf 15704998062) (lf 70925010214945) (lf 3277185) (lf 120952453726222)) (node (lf 4362543145) (lf 69826438291503) (lf 1112510063635562508) (lf 846764696245076000)) (node (lf 869299194305118368) (lf 139104664395965) (lf 135805524607046) (lf 8191237177614407335996)))) (node (node (node (node (lf 9887652997285959254020) (lf 8781650081564498575420) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 876635) (lf 70927023808609) (lf 990868890009583628)) (node (lf 8117414157133615939724) (lf 14832853147) (lf 3244369) (lf 8781713105571002810380)) (node (lf 15906218125) (lf 1941733) (lf 7084324430306089467934) (lf 792718201510559770)) (node (lf 35738222026781) (lf 8121131093) (lf 135805524606990) (lf 1071944679627030560))) (node (node (node (lf 1736860) (lf 8781641078763290329156) (lf 1736860) (lf 1736860)) (lf 16040845519) (lf 3326221) (lf 6936696424625011425292)) (node (lf 53328528793629) (lf 9298167940976811344076) (lf 3293535) (lf 87969520418830)) (node (lf 16174686383) (lf 7449976939) (lf 8265006135112823734324) (lf 8117450182627737239578)) (node (lf 7084401006900703232156) (lf 2023655) (lf 98418102419504) (lf 846773495559323696))) (node (node (node (lf 102265185861787) (lf 1071986461069115462) (lf 102265185861787) (lf 102265185861787)) (lf 14832804051) (lf 3211553) (lf 792710508821479436)) (node (lf 1867956) (lf 9371954918371161129118) (lf 3539315) (lf 103362683437070)) (node (lf 16443220149) (lf 1639370194860933164) (lf 693631311851765772) (lf 8707863086577828479002)) (node (lf 70922862567473) (lf 16846119099) (lf 1112518862949941308) (lf 1062946276331094064))) (node (node (node (lf 88521223397517) (lf 8781713149551467921500) (lf 88521223397517) (lf 88521223397517)) (lf 16711950549) (lf 3350935) (lf 76971183226892)) (node (lf 59926672416781) (lf 15101321377) (lf 138554572243011) (lf 8590589966)) (node (lf 8120639513) (lf 9372026984762366017742) (lf 1071933685114978316) (lf 8781496943784004911136)) (node (lf 581699) (lf 1139548161054572732) (lf 135804450734160) (lf 103359462293564)))) (node (node (node (node (lf 112161730035853) (lf 1071960073998024764) (lf 112161730035853) (lf 112161730035853)) (lf 1925325) (lf 70926620958785) (lf 76974403993612)) (node (lf 52229017165851) (lf 14698569883) (lf 3359063) (lf 846761396367736846)) (node (lf 61026184060943) (lf 16443547845) (lf 102259413696552) (lf 8781442897289941483546)) (node (lf 35738221977645) (lf 7852564533) (lf 135800021450778) (lf 8781641058972081029152))) (node (node (node (lf 2080579607) (lf 8781713136357328388164) (lf 2080579607) (lf 2080579607)) (lf 22549364817) (lf 3260687) (lf 8117288045344570212364)) (node (lf 10625756967207516225564) (lf 9298154428528259072156) (lf 3457383) (lf 96762392346638)) (node (lf 434227) (lf 16040960235) (lf 1117024661869101120) (lf 990876586591436826)) (node (lf 8523341883) (lf 2040053) (lf 999897535378866224) (lf 8191237171017337569328))) (node (node (node (lf 1286173) (lf 1062970465587003472) (lf 1286173) (lf 1286173)) (lf 1810645) (lf 3457321) (lf 8117414146134136815628)) (node (lf 162730942472230) (lf 70925010329693) (lf 3506553) (lf 999906875724562446)) (node (lf 466967) (lf 139104396091621) (lf 846753699786547212) (lf 792721500045443104)) (node (lf 96718788228421268019740704) (lf 68727731888189) (lf 107764152664132) (lf 990888683635441712))) (node (node (lf 12684861595) (lf 16644833494) (lf 3178821) (lf 1071933684510670860)) (node (lf 11879686285) (lf 6913040483) (lf 138554572242968) (lf 1071986461069115406)) (node (lf 11585104751533025091634) (lf 16175194349) (lf 135800423710734) (lf 8117450185926272122912)) (node (lf 11953940565910847266882) (lf 2089087) (lf 130853897093200) (lf 1071960072789737532))))))
set_option maxRecDepth 524288 in
private def p15892 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5ce4038435098e0fa43d680f706ba0e74125835906760ce418381d1100602d42e685d103e2082c3f5824d03f20e1c225852109fa05cc02644d7900e074447143e9854e07444018807060a0fa419a812712250fa621a84c707d10a9e0e88803100e0024404833709ae026426c802d0f5a03dc08f8013002a0094001843b09ce0864153835889c70d5c270c307063d1366266890489af201c404833703a2200c004802d0f5a03dc08f84cd00260054001805f004622ac21d880509a30a1410c44cb850a10a2240c31d01a911ee02c8726884f01d439343e991c20d62182c0f111f50b5e1878327060907460e886cc852b11ec1f441d1884e022c0e88013000e1fac134803683a30744149c09904cf10b4106c4390041074617c84270b9e174c0e8843b085e004c00387eb04d208a44488267041a0a4c14a83110729074616b880503a20a5c23ec4b90e4d07462138481084e2414045843508ca07444038427120a132c404808b023622b4485847d0041132e0048337023e13340098003000e008c3f5843b11220a0c10c42d7884e0bd414882d7087610bc240c013000e22443f542d785ae008a0e8c13303a2033a16bc2f50522201c0458427120a1204404823705ae046c45681f30649120614882f5066e047c26582d707fe120426884430045132e10d84cb112e232c21d44cd885a10e444444cb846e222440444b9814a0082240c337023e0dd223ec099009e0294192880505ea0a4411b82d688ef0c9416b4427900e03dc4824405800e109a1dec23711a10ec60068480840307d4100420583ea08120ffc1f503fd080e0fa820284df0ec413742438762090a1d5c3ab0779100e1d6840484270eb4201421183ee084a02ac00d00a9014e0068052829b07dc1084051801a014209fc13f0299009600580248043002c010420f83ee083a008c009002100560048014802f002400b446f88fa11ba225c47d0895001623b8004888711dc221421989c60862147c4e5051d11462758450896312e42784475897211d2253c4cd09dd122626c848888531384214448f89c2132a246c4e109610e1e26b8386851f129c1474219891a0862245c48f043110a62458218800b10a4002440f876a103a205c3b508150ca61db832884eb0ee413a4915820e0e2225ac4cd0969244e07d80e8922305a4487c15300690c7e07d80d484cf08a4133831f041923d614a88f4921b0c1c06a490b83e61c9a484c21b04420ae2267c4b9099d0c3618683190729241e19b840106e9241601687ac92070f440764901846e0a4417a82d291fb085400388fd047923fe03d81f291fb1254217801091f70d2c09380e891f30f9c15848f783d605e401a48f585260e52261c8f500da130a47ac63d00ce1c22226c4e308991ca6394806b00e21c22394c79100c61d1a255c34d01dd115e22b84aa86070ccc19883030651189639486370c4a019432f472991ea0184037872891eb1dc40348702885f138c21748f38fda0f843fa432582920c9231fc3e706b106460a481cb032118b631f806d00c601c4316463f8c7e01cc03586208c7f18fc033870a91e30bb415848ef82920642465c4e307b6232a476c1d5026523ae1a78394915701a4455872691d3075c0d448e7820a03b2233c47708cd23960a980d2917b0bcc45e48e3900623861f0880a8a6314c428948df83ae1e62261c0630c55118e26184e308c5237645f849489b7130c27184948947136c25148db869e0d341ca48978522225a46cc49d08b711dc22d48d786920d1c1ca48d583aa02fa469c17d01dd234620482d6912308a444848cf8696233608280e888e7138c23948cb89860d62464c2df0561231e0a98038918b0a7402e48c381ea03cc33e443788ee10da460c105003d1166266845888c7118c09948bf89c612aa45ec25f057122ee1a582269173041406948b785220b5a45ac34b01d122ce03882b0916308b4457c31d041122b61a580ee91570a7402c4531803214c2454c21d04360b461dc83b505a1113e266844e914f228400948a387ce228a452c263006d228e07c807306b221fc00a48a190fe0d62232c4b908c9227e119801e913b08a4103489b85d60902263c4b9098d0b66116801e85ab0b6411082d49133088c11282d2881b0ed4206489785ea0af2248c4910431225612d8494912710dc23b849c89d310ec273c4e30985137e27584e889030a34052805084b7138c240420784b6081a242c43708ee121217fc3af05fd11ee23d847d09cd11b6275846c89bb0c2c1ca425184a20e52269c63b0c72085431e43fd87fa012a24fc1750756127a22fc4d308bd12fe0bc81ec87fb0ff426f449f81c60ef422f84d309b900ee12f803a88af138c22b4479894a134c25f4469888e11762728468889311e426d845c88570e4c0b443fd885611220bfc14102fd0fe6275849e87130d1407441f3852e01620f8c3fd07120fe20b1c1f302c607c22a8c53f0aa210542a94891811609a415c488f81560162241c4d9090509c61d88270884f004c21884270906080a446c433095b13342564247848e0e52445c1830152015a444c11f0045221e14e8226910b0f9c1ad40138012004a011c00b0045135613783870942139426a448789c2121a441c42d0873138421c4881889a138c21d487f898e12e421a4243848609ba192c1cd07a6064217fc2ff0649) (q (ReplayFast.packedGroup 6 0x1c446a497982aa034a4bbc10301d1100e446801486cb0b7411f4261843a0d920e0c1c1080503ae0c280ea8467041c0764117862e08cc08b826092eb0a2c032805092e701c4170828511f10b0600382008487121c21c820f004209b4160415f81ee004a026c0430485011e026815f008d25c63f5823e848307e4120446b88d604fa3d6c42f0f5925be030844892db024c01e496b8462025400f4969864a0dea4b3c00700252596094816892c705a409480e892c3124c11e447d887212e213dc42f0377125411e412f87720ecc13d40e3800e11f206ec1bb025e0374071437784ba23d2110c22504420edc1da837692bf019c00a440583ea1012440c13308c2008a1d8c88107610b4e19b84288583026416942bb857608741604805800e20124aec40105952286450801692b70d140764959912608fa4abc215113505460a8803492ab110401044bd843e11a60c280ec889701a4224c0070021038e0b780e286d3061402d404b827e11a4025436386c6087c1b441df889612f2071c0e30892077a20ac215047507761a58912837b10540de81dc92a708f44a8c7eb0045232614288c8845b002c052828d045a008211cc2dd0471253e1748238929b10a4260835888d7117c235493f927e01621b2c22506c9252e03d82970571251e11282b8928b024400f488f853a201e03e8058900b01bc008480380ea223a088c31702211fae221849c8edf027401047278912125a366c8930021174e1ab85cf90fe004a248c893002511b6145821888c310e4230410d81460092068c29d016500c6068803100be2304082821f01d203b40e4810c87970cfc1bd422d88861242113c21f01d102f614d822680630f2c018821d017a1c9c02c805b039604362e785d3122102f61e5810d087622fc12d844d0d9a02f40688031045a1fac0fa8233100e08c4401800b05160144000803704960acc102835304310f2e068801b006104363668021017b04343b7809d017a1c9a018c6cd115e1fac018872701a201f446080d0817b034403e810d0ede02640518059053a2012018c1f5001604343b7809d128a2014146894b10060b844a3843b087e113410c84590762014c05e80bf00620f2c0dc817100961114236817e929703444a4c0911239251e086876f128a247c4024945928a200c145810d0ede02740fa800b004210ec226821900a605f419a88e701a1251606888bd8522024445e4943823e00924a0c48d09510f4e1258200839b0f4c0e6840a927f072c02d493d91a224ee48f8443095d089e1a78226840f08b4103493985e60ada49bc283085124d6040891c81a303443664933866e1242468c2e111a124c6040805a88df0cdc1ab438788de0e1a496c09f051a014232ec28b013a0846227805081a3197408682110b9e174c49680070fd622bc131820b043e00dc01c809702a603440b4818901d924b632e810d0ede0844401806f11060044393842d086210e42418021123e0264402829d00b2017449487eb125a092c0198205125f0c1c06b492d8072173c2e98153125706240b445cd91ae1732494c263124f0c74105492588b210fa491c05f1239248604c8020923f028c010491d84be00da23dc27304910846086876f0cba173c2e98211113a1fac00388830e4e0a5c23d843b085e004c078891b80b624660c4891781a6054c0b4447b842211ea441c09d00c2121601088830021084632e810d0ede017c44e87eb000e004421684390422008223ec485002111ee086876f08fa008404c809d08f5225e1a585cc84230274040872682e70b7c156410d82e6084444b8233003e05cc0868896921708cc086801e912f1b3432e8173062e08ac44b87eb000e035407883438686008a1d3c035074e00da0e2c1c503d912162428202868710ec217801286830d0c1a08394920b0c1c10148cb8542063c02d480982020d9223ec291052e11f440247f784da083a3d6c0f10025109e14f8394874303c406a411182220352108c0270fee08443664315820e22aa108c3150fd6197400388cb00be005c2168487087205cc1a285cf0ba600b43d680210046026408d811f10120dfc0658427100a08dc1538379080e0c84193821104da09e413f82d30742091a213c8cb00be197418a87eb000e005c2168439084e008218ac173045708ac18a4887868a040444348ef887610bc00a48e3885a005a207c1cd07a6103a26ec31309b90c5618a820884c30cfc1bf836484a7094c130839491c3046c011405585160152213c0a5084d234614282ae919703c40b988ab862e035244bc11b122922460e488ee910f08ac1c1831506c9113e227843f004105ce0b980270cb917461f0835c8b9b08dc44344f187c20d62277c8e701d2046c0be8023110201521bec07500b10c16092816882e705cc36642a786fa0b54149c32104da08420e8c285092105ce0e88803100e173c2e982a7060a05cc149801500be01a439380a9122113b608d891286230a2c0294173900e0a9c18281d11006173c2e9817300260054003805f00d21fac393805900ae00dc10e83d7053e09ac1ca83110411135e23784ec860b03dc18287ac82e707444018433095a05cc02f88ab100a135c142880b05be0ab4275c24b006d13961ac83e9842e0ac20b9c3e90f5a201c07b8433095a10d426381d11006135c1ac821702e60aca26cc075006d) (ReplayFast.packedGroup 6 0xc1c24a87ad01a9280e0438034876b09940ad803885ab0ee41da82d4940303d41f3835c93ff0f6c12582ba93fb125411c49fb811600da4fcc3e700d60ac24fbc3b304fd266619a899893eb0cdc10c44d5849e093426a49f381ea0f9c4a649f184aa0a624e5c25f139527be139839493db087c46649d9801a27624f5c0f507ce0d6619b835893d30c1c4f3c10501a9279619a88cc93c703d41f384e580e213924f0c40707b1277e18381fe93bb01f402d49db87c619124ecc28b05a5275e0a380d693ab051c01c49cf8642273a1bdc8d706f5274e03f805a93a3075c1f181a4939f0e1419648ed81ea23b24e6c10312f1272604f89c8939705544b649c980c6235231fc0f50c7d0abe14582ae929b0cdc4a649c7898e0d724e2c231010a2302157c065055d26ae11889aa9387076c17380be93830034145899f137f0b4c2494115822a25e24dec23f05de1a0225ec1850206039a15ec25f0579020e0848083097a007a4ddc07d006d26e603f8034932700344c943ef80fa015a1bbc07105c225cc22b88d4857b0af415c83ef11e90af615e8377057524c614b8930936f0bb40ec80be80bb017404b49b5800e01a44d389b1911a005a4d3c28b00d20ac24d2c21d044a0d9a408c81100ce01cc3a948118e5e01a440843f187e20d8a4cec0070923124411e4809868a20223d2c2dd05d21e92164c1130591264e146842880a70a3404f80528483090415a498f8292016a43ac2e505de21d24c6c2150479260614b836892bf0a84213489181da2244074493985ca08fa451c2ef047d22564ac801091170ee40b44819800e085440c416d912a08e2025c16d00951976032865c903f0024451481d80ca260223dc0f912bd11a60818468868f03ec2404299853211ea119c34504650b5e1a382d69033206411e42c9845e0b2240cc89504050dce19b8372902710bc24a899e90170894076480185be2572054c0750152015c3fac1c3019d05062498201055208ea02ac145028201523dbc2f505711de6174823e8e630d1448a8233039204aa36bc08103e5199e14889388bbb01e444540ab815617720c0c0fd0302049407345dd853a01e402c44eb901613ac400821512521fd22edc99f112626ca275c1bb0bb6204c217825b131a206427586668bb708f424984390ef21edc2ed881f11121b5a2edc42f09261de421c88190cce1edc2ee85db0dae008c08d8915115a207407b801500be01a43988189122113ae22482c100be13aa3bcc98f005a1de24c7c8190cce263c4098993092a10bc4d9880501e212043fa4993931e226c409498f847a1254217898d1032199c0038923002126164d180209033009c3bc8031130a0b941758819102622f611888bc930b00c436b89850e62009c3bc809d131e25f411d498f8062263c45887f4931f0854400498580fa26124c6c89d0fe926160188985133a204a4c2c6d7004e1de41758985103208fc2498439053a1b5c0108987813201624c2c0a31307267c4bec20d0925200e0df82ca8c5b08f401844d79342008a1e4c30708dd084e14e880283bb0b9411d416f81460b84142816e837f06fc1e4817f09ae084a093c12703b91896316862492e308f4449801488ef071c0f742c987e20d9a028c00100a105be4c182c880f7269c0b789710dc225f433889850f02261c14882f5131a017c046807b11de08dc01180210236026423b88ac931b24744b84987905e20ec4c68493130d263641d882f12fa19c4370816f134e10e44c6842f092a261e4c3823e931b0054011811b004202641a580e90206264a4c2c82f0dc225c442082ef047e124c21c898c92fb25c44c2808512fa02640f9497d804e1e044be86e0930b009c3c086e10e7202744bec16f134e26143e0898f13420094230813292e320bc41a816f12e219c44be823f092a10bc00a899180be01cc4c84971906a25c4013878092e320bc0b789a7130a1f044cf82eb092a124c24e842f117e10e422d89710e7226cc33889b112f61fc4370802502360d2c4d249b380de00524d8c09902de20bc175899f092a10bc45f849d08b625c439c86e1014626be447883a92e326143e0828b00ca0abc00a824b0ce225c404e86e092e325ec3f88963811e00da0b7c6e101e2269c0b7811b116905be4b1816f0ce1258e07889850f8203cc3f8814f12c505be078894502de20d24a2c2311289258e2f385e5134e0d2c4b1416f905e210401182e912e104c6098816f026526b63f880f30ce126ae042801e935303cc0398014934f26141c240db82aa036a1b4c07f06d1053e0a780d29327264c3f849a5821203aa4d1c43912c1268608d88ce931325f411f4095812a08c44c4499f85d608fa4cec2311181263e0ed88409313045400f497f83ae25fa1bac3750045261637085e50bce00a43388985092a124c2178439131220d4016878100de005400880f10002008448f865d013220ec39c829d123201724c4c985092610e4016898e930b20bc11f8985131220ba4cdc18901cd26660be88e6932f0ba41f2894f132b2374158499380be019c039873903e620d24c8c7f102aa00d24c7c7810dc2263648f80211076026404e82910e72020402c498b814200824c4c2ef1081261e1718840930b00b43c043758882133c1ba49838976110c010498185160274029497f87ca06a24bec2e9108113be08284ee92f7))) (q (q (ReplayFast.packedGroup 6 0x8c611880f1090108c63fd8031003e08c433040858062007c33087fb010a08c62c189290fdd021600f866101ee0c5440a401f8da2041400f89451019007e01387730062007c4cf8493087200a444487b0803f007c0138772803f041401887e70fde1b443db880d0462007c042872b013a1fec10a89848fcf1edc44e880c8b27164c24947b780620bac40b823f09261b4426bc43909ad1dc61f6823e8d6f0d1c3f7460788de13a627488888bcb076c27545c38882008a2e0c17d046516fe10985c1114a1fbc2df83ed0829170626c824b0426125412d88a50fde0b043fd45bf8ff6084c3b642c1842a0b022dec3e107ce13aa2d9c0f901e61f9a2d0c1f10a8908b619b822c83930724076441d8aa21074202c419080910762088540880b10742aa42d9800e101400b42b980fa242a150c29701020ae2084c10905b1061e15081868b37021c485459388721dba2c0c00703ea0024145858084d309a40f24581885210b4008457185d6267c24a88bf09ce278a1f4c87f13650d6e00a84350866131c25683e906b5004603480108a73092c105453781f6039a01dc08b007514be0a381408a5b14bc0b081470a5a280c2b8452d82c200b40cb85e5000e164c2e0852d068603c4295452d8236047c0a488ad0c0d05860b0812d0a5a00ba29ac8d9017d14be0a482328a5b058409681050a5705940a480e701da0d2c095446188c223b2287c217056505860cf81608a17085406d450980de204c00841eb8872124c4cf40ff81fe2512068c1650292015c068898e83430524080895a833f03ec514419d823622b20cdc2fb04f105862db8161042a16d40cbc26313a905860b085bf0b42051c0ca85bd0472275424a824b006a22fc02f88d0832b097c4ea416182c216f42d08581032a12744cf41958292110c3b780210b360264462416185e605840c9802e8233046444f4193828e023c01a41618b42058417785c282c316cc0b2816103d605240a381930a6e14e40ce819b0a1e1adc29741938292051c0c985350342067c28586b70a59064e0a38193032e065429585090d6f00640174187830e274a15ac071056918b607c8a188b630c1c1aa448f891e12a22d7c86905c2218a2d2c94f09d5168e4ec849288470f940ec84228b07001c10a84908afb085431644d184c6082a23cc0610e6d10c626889fc880b101421843ad851601941d642b587ce0ad2215c22312251016241820487e3224c4ab43eb85d621d21c6c2ed10b90da607e80e886830e34215425792b2004a01bc257006d0c4e504872d00da1c32164c0d100b509ce092899a84c309cc44c424192062242026c47900990796148808b0f6d07860038073136206de1f288c881c71fdc13c40db880a044406d81b700da038a0dbc1b701c7138407141b78c5a160c03380730c5a001c18f802d060e1c343ce82030dae11fc04c820c828301d401a40db8482036c31689cd00620c545128007101e247404088830e5904f6177887881b7036c120413b853a0da206dc00701b600c409d8383005a04f40718011060e10bc24a823b07da0fac3b8413d81e200b42d185a5000e017c0a08771027a00dc1d3802304aa046c1a080e88283168c2d2838301e2001c164413b8c5a00b43ba40db8c5a04ec06d802d0f2904ee06d813a827b10ec21c825b028104ee0038a2300be03c4316802d02761e74034870d06d20614405413b8c5a00b42d885af01e204ec09e81e103ca05a209ec13d0236254a09dc62d005a16c40788007026e04ec11e849504b6080412581b7069a03a2120c24104c215f401842618c5a098406d86f284c3098406dc31701b5098631680070626288a120c241005a1aa2120c0f10c5a00b435782610c5a001c0718011060e10cc21784ad092a160c1c183f1005a0d8c35883db04820ba435b426181e2160c1c1802d04c1160e01686b28afb03c431680070da60e0c2c180e300220c1c219842f06c62024256849507b608bc2be86ce8b0718b436983830b061614003805f00de1b3c164c22f05922414404457d85d60902189c06100de1a944c086f8861703c445542c9870608bc404830b06260b221f6c2e909d50fae117880885930d1411788f506ce0fac1ca825714220ae2130c57f0afa0d14164895d0d6209844d2806906160c4c1f684270d392576358806906d21a7215fc9f10729089e14680a512b906de01e8159036e23d45178227057d28be01e81b101cd0fc61c183f08c5b101407c89cd000e0c7c18382030906125c3164a2d80fe0162198c3b707660cc2515c28300b128a60a380d2944f092c1244a259136224e449880494471b3411e4a2181fa287a482c905092910162708404943f0da411280ea86f710244f8837a920b096c4824a1d80e6019c3a34a1b80ea244250cc3e306b1173e2e7835c942f0f841ac49c7938e10d22e9c0070ba5285619b83548577022c15d4a13866e0f841aa49bf937e08f2508c2db047506de0a38149036d283e10b82ac941b043c4bc4a0b81f603b2478c9cd09d5036e08780da8dab092c26c45cf800e173a12ec9cd0da9094612e8250875b0f844784371875a0ebc1b849b982aa26e21d4c3bf02b609941d448eb81de12ac47545d3866e174a17ac2f5116d282603380610ee90aee17c825f057527ee12f89fa925b01844964a0785de2142502c34f01d11eb60038819047a) (ReplayFast.packedGroup 6 0x10760538453094609ba208c1270f05102e03988f8816701d402b409181220a5c02c893f016506d60da896c87a319740008882878b1b3445141c5838a03ba1bdc8ef0edd090e03680f90029068e1218960827f1054393814c8177068c05d4041808204fa1b4c72900610d0e08f82a5800e0d0a0dcc0f505550666152821882ff0f140dc819902fd0c0e0b3837a85e308543d641ef86620c0a0f6c1f713e906b603889b682bb029406d40e5838605e40d681ec81030e8c1e881b107e9017603e807f010207bc23b81c300b9037e072815d01bd099e09b836883bf26844a940b9800e03cc1338012808b00fc05c8044808f0bc40ef804687fb028c01083fb924a23521d5c9a311110a6612882988733139c45f82e907c2283c278439789d20d620a7c103029d05de1e883fa827f05dc1fe8397075501261cc8049088e117409f43b985d20e02140c28104f20efc4f7439f877227da1c9c2e908f217421c0c95902bd0d9e08188b486c3085c1aa4173850a0f840b9435f85ce089a16cc0210fd6226a120c24106cd0aae0e7864105561e5411e86b3092610e401188890236233c3d342ab855622c43c042ab8f2a08543c541cf801e04b4017419f88fa12a206dc2ab033e036c38080f5139a1c0a0cfc19f0e0e22c438287090d3a0a5406d87010046222408d88cf0e1d067e31082d90e0a2274384870b033e00542178495039d0b6638385830e110aae18a870c852b1fac4c641cf847e0ba438840db81b61c220dec5b113cd036e0148621037a221c38280db042a1c1a0dec0290c421c341a387050afa1c1a0cfc9cd0c4902ee05d82ab052a06f20cec1cf02d103861cf846b01c105960cf8086828f03242a04087828e034c07881970b6a275c18385b902c22754231824b00be021c16c855a829305240788a288293067c20e819d02ca0e040ca85f5025616340a481970bbd05264eb819d0bfe047c1c98165060e0cac0a4836106be102c30185250a5210442934149801607d40a482a7066e11bc26084c9085210dc141828b0b3a14bc4ee82c1100a15a21c0c19d0701118e0a38034883b06742dc83818a5a0d441c2419d86fe0a9c1c0849713ae0c1c0a380d3032e0524231819d02061072231c55b0b6e16e440c85b4883b118c20e858c88c7130c23185610b9220642e244c38be215ec2c185e888c70f8c0eb846306b91076301803100460f8c20e843a892f051c45c447989b608fa1f8c3f10cd9109e4e98187084d112e199832f064e0e121f8c4790efd0f5e1f883d70efe018c39b43f18fda1c8c032876a87af01c4035870487a701b403387048593171c03985e284f7130c0184207840e23cc0b6420787ca0f8c41a41458592015a008c9ad01ea03dc32c40038f56004432380310d72009c3ad82070f5e000c3d4821512ae164c24985ab0e2610e42eb801e810b169401040118f561ae401880030f52085413d80030f52081c3d78215001e00bc1f8800708961124389805f0b7e13640a283d28007000c45886468007081c3d783d7092a10bc249800f005e08ac131816d09b21c4c0348011002a000c04289d90f690f5e01882070ee21eba103c4970f520f5c1038646892f0f5c32388bd07ae191c35c80270eb600c400f87ab042a16aa1ebc89d0f5200c43d58215113a0f5a241c09d130511fe0518942828b11fc2418439090e125c010820f058a08ea0a1c263050100160a1814500090f5e3d487ad0f5509d610f894684030f5c44841198eae028c352408f811e04620f2c7db040207942fd8274840308043ed465780fa23022c9c59311351076273835c8213023c08442018d8e079410087e3083a22f43ef441d8cae10743b4465783ca08043f1889b092610e43b785d70e41107601381e58fa2195c0f287df0cc21f6c49487c50543002447e41e58fb624a43e285fb0cae0794117841d133907963e887db0cae08043f1825f03ca1da449487c5000e1b1c44187210dae0a8404c82db0d6f00843f584148cc7097c0f2466184021f8c037876900d2084c390420184021f4211cc47d085a25ba100c2010cae08e413ac8b10f8908e636387db0402195c10a85ab004e1da2100c7db001e0b0c01789290f8a085410087df006f097c04582f9006e09d413c4201800e08e424a842f04b6112c10086d50e4117ee10a87d08b670c0c2a8c3c102d110762d988f0880b10742a884050a8516ae0ee87eb123d09a648f87eb127108a61148268883b0ffc20e43a986360ea2240c2eb0f490b060b085aa854f14b42fd41f3846e0a9a0b6c16d006107ae0f5888882db05b449487f0839707cc498890f039605a20b6c2c102da1dd2160c6d30902007c16086b7101e289444d8663092610e43b786608d6f22f449a86630e5a001c44146618e5a175e01085d580fa169614e898689031b4c2408493087205b448f877489030b0411e4341814624e43f5894282db05b4013866282db0d04407800f02d90d0636985d70baa009c04580370582198c06d87fd0f6608f42c18819092603c4183843901b2008c444815b0236206c46b80e882db05b4160c2150ff905b6331816d0e5a112c21784950b4905b633184d90426092c00f87fd02da0b02169c1f705a508c6057818911890216078834b01d2239444881290681007e04287b10d6e007c01882150ff5007e00f8661010a1ec411880db0fdd)) (q (ReplayFast.packedGroup 6 0x20c19f418385d61adc04c82150b56120c0b0818300521c7c44787e08307120c4ab84930872008c08d8571020a273407388e50bb224ac397411384ba044c17f8183076f00a43de41838306222217fc00b052a263424a849303da10e4141876f0042026440380290e35044e089883684bb058417f825d00520bac11f849509ce22fc1db83bf822a000c4f48360876f07dc4e0857106db273434f858500fa243c460821d127e05a212ec25d00521b1212ec57104b90bfe36e86fb05fe00a436042ff842a08f424a84e713ce0c1c23780f505b32734367411982320b6407e822b0d2e1a3430d81eb068e194a16cc11901fa058418a86970ae61a3430d867103d6085432982690b261a4c31780fb050f08c448b411991620a1c1db80fd062a0bfc08c883b04d21b8208cc1f7042a255c2498439090e0464005859305b216ac011814d0eae02641b68937100d04664ab849d08b6125412d821505d61bf401489e7139a1b0c183816d03fe01c446a89c9049626ec08c4287876e03f40b0831505fe0efc37081eb050d0efe014821505d60efc0f586b70b26175438e43bf92ae127422d8493090e125412d821505d60b0c2c885950b2e1b0c4f389cd060e0c6c187816d03fe01c40ea88d5018204fc107803f13e20c8c1ca83c309a90bfe17f86fe876f0c5443b86f9106a0a5401487dc86c30f9c1b08266867f1f0c2b887f2836306c40f281d90005066e183853882df066c0b743338ef21a62193c3e705d6267c24a88bf09ce1392029c1f705d608fc24a8285093a116c249848d089a15c403289d9013e014c4e18802850f00a43e041b980e20ff4143809903720082185c2eb0ede027421d843f117e1164157897b0496258c0b642ff85d620fc10a86b70b56164c04c887d111e1d62123c0290d8502f611b88bb017a091a0c1c4390926060c11f42d1911e1d42143c9af0e71099e1f388b2844322c43e041bd846e088416841bb9112047c23041b9887e11644bd41b183aa17920cdc93d04da092c0cd418385de20e2026c04d05fd044e10a86fb0b5621cc08986b705de21ea089c099013a223c3a9400d801a11b207ec3b7024e03f40dd828703761e340dc863b076e16a40b081130f160c7c18381810eda03e42e94181829e06040b4411383760edc2d483d681fb03f409383b681fb06ec089878b0f0e06e431d83b70b5205843c68337103e1db407e81bd0ef503f61db80fd037606e431d85a902c2160406d8267143d044e0dd87870f1e06ec115877b037218ec1db81610706060c115877b0616259c216843907061ab42d480230042046c04c83270f1212e40f080db0eda01fc02b8a2d022600d40d889a4864f0cfc11b89f107960de4203832709ba0e541df8332830706ec35681b90c76001c2d4816103de0f043c781690ef20ba424988950872017c039806900421db406d80990306015a1dbc1b9005d0ab611b80bc850f22743bd41bd81fa06f2133c137055906f6457821f04ce0ec2091c337001607dc11e81bd12a610c424a8493024607b421c8487050e0084107804308390cbe1db83b3065d07ce04c811b03e506ee49481ba8557124c1b241cf942e136c3bc41bb83720aac23589cd0375072e0788978837706ec10a876b005e1aac20883370396207c26484c70efe10dc4aa847b0132111a0e5c62d0f0906ee0e5857d0ed603e420881bb09ce0f2418f41cb82c2073c2d3876b01f225c402f83d300e6072c3bf41cf8b06073c07c800288d727340dc82ab09a611ac093846b0c860cdc31b823d092a0c7c273830713b60d52235c6390c1618d414a898d12a6190c24a811b069622b4273847312ee03a40be80f10c6e18d4322845d87c627441ae8429829624ba20ac4810f410aae15583150f010aae20a850b062a0aac3b2441583720c5432043d782c20e0c1a28101076303a447d82ad824a16ca154c2e9027d08061d884b8837b168c11e41b9805225244e688b103721d8c00182a905721d941f3875f0d4e1d7424b875f0eba08543b3823d066e125427381bc83730aa422e82011162128c0dc83d7082a077c10a878109de0f9c24a88bf09ce18fc10b842908d60ab2227c4d70925105624b876a83731ab435486ab0d6606e410a83e7047a125427389e906b90806458841508f208043c6876d08ee1e2a100c4790016113c274898d092610e403e80211112080404c8a2a89d31e0c23b878088f31ab435486b50d561acc4c684db13d511ae12589ba88bb0ae4154441588ba1e1a154c8b101b60aa43af876300061d74145806b042a265c0f242a988d611e425182a907af1e2c3b680f513ce0c1c1c9878e855313a406d82a907ae1dac3c083e7082a13be214823e882b0a2c24a88bf08520ac2154c0db0696085414588cf13ce046c1838023087610e412d8493040607fc20a8001055213ba274c1610afe130e46781050252245a251c7870efe1ac424bc21503bd11e608b846b81b61cc4458846a88ef13a44f5446b88d61d7c3b387630eba1d940fb85a3131911ae006846b0f1a1dec3b687870f1607d414589f288d700340fb845d089e0a2c10089f30f020a54359420183ee1ad43c18215131a254c24a811b13ca0862076c20101d9113e3548777052a1daa188c44f062111763bf86b10f3e0a5614a888888a70a1416e82b084830d1412044478dae036a214c2e90f09) (ReplayFast.packedGroup 6 0x53c4b289768083010409380c0808303f44fd80410182045c49480430c9e19b4348898d092a124c27384730872008c08d834b062a22b44bb80e90d1a05f432f80f108b9010e49480c105ae010407e811700920d4411a8043010e1574324821503ca0ba44a786b7092a126c24988bf0962121c107826d02520ed432882f7017a09e2021c351022e03041a58043042a19d43bc84950926139c23984390046046c456897702fa19640088a0108522742021c11701820d2c1a8836b12a608f408d811d092a126c24988ad12ee03a445f84e708e612c421c848702fa03c4010820f029a010c0f8804b05d20e4c1cc81290099012e33a84eb0b7a280429084fd0612037402581a4809324a402080c1022e01243298649062e0dfc10a832d03320792024c117062a19c410a80c10696045c11e84950936124c2398465096210e424380230042083c4e683b50236010c0b688ad01d205f40bb80f10d320ba40eb83e5026a10940d284fd02ea0122020c1170c2e18340cd8351027a184410a898d092a126c24988bf09ce12c4243820f0c3e0ba41f089cd0c1e07c408981d709fa0104212413d863a035430f80f10279066e08b80c103fa186c308831706fe0854196861f03330c84154413183362802060c0fd005a030407e8131022e22743398215131a124c243820f04da097c0f64183851627e2098c1170182060c10a81308307045c06083150d2e1954347861d047a124c21c89cd03fe0f841c285a0826324a433940c18182042e01680fc81830c5407e89fb022e07dc060821502160cdc0c186110cda19240058889040e04c421d80110cde003405586268307042c08b831d0306193c06a80f1039e07920c1c11702160c740c186171112047c22084cf139e0dca0c1c10b063a0cdc0fb81830016222421d843909ce124c11f819907420d620c1c31d022e035407881cf0c3d042e08b868d0ca6080c30d40c1822e042c0c1864f018218320c1c23d092610e424a84e7022e222430b89eb0305042e08b86530756186a075c345021603aa133c7e50a1620fa12ec50b0dc105be05a82c302dd023604682bc8493228c3724247831623aa0f6c2f904f104c626582aa81770cdc07b80091112047c303843b08820dd44a8842f09ce07b4232823f002a0d641e381330262104c1cd80ba84430f9c287881e840f0cdc08b86111112047c220843906ea11942498133047e106c33a4203911210e4249833283ff222434d41fd8456186a0f9c42d046e10e424380230042046c04c8379052624020efc073036d06e61cf883d0bd208dc1a588bb027e1024166855104fd063646e89a6827f10e4243802303e6008209ec2e9047e12541c9819b073104a61f0826d02e60b1c1258421077609f2091c28505ba26541b24119846e22ec1a580ec822f252400780270009044e1f38a0f0c7d030605a81228143081c41c409f93da230204dc6970ce2194c14a861a80a70c5430d4005800a014c02ac127005d014e05080fd00a60bac227823e80a7049c45880fd0142027c029821500a9014e05080fd013e058402980558d7615c44e686c880a7226c24a84e7117e0bac1df857106da226c2498487092a096c22688bf05d607dc032805505160034157805305620ce419d8353040600040a6820f12ea0ebc04d84d4814303f404f80a1116205840ef8215076e178c467811b0252008c220816908ca053c06040a19162027c07e812701421b72060c8ed0fd90286360898d09361194467811b11da0b6204fc8b1022e03f404f80a10182085417580290442045418581b902d90306227889a814322c408b813d106a08542d588710d6e026404e82d0813f22c407e81610142045c370811502da091c4ab849d08b6124c2438495117e08542cb85950b220bac0fb807111aa075404c80c1007e04fc10781130d4a003414582af013e0c0415883df09a9044e03e83ef121e14340e181688143045c37c400581fa04640898161125209740ff80a104920bac11f84930872008c08d898b066e126c2678371001612540f68289090e096c134848304ce288412482eb047e124c21c898b066e126c2678371001612540f68289090e096c27388bf093a07dc134818d042a04fc107832305060ad41b084d503fa0012141c55f09aa277c18f42678c4e155c10a813f063e083c191833e84930bac11f84930872008c08d898b066e126c2678371001612540f68289090e22fc13481eb090619242ac8623097a085409f8003041e0c8c26a82b4831b0bfc32c40a189060bac2ba85790aee19cc318821512ae1adc2d58495092602640508695117e121c462829d041e28b41368665056a099c12582890492135446382fd076a05a40c6839483ff002c2b7868f0cda085414a898d12a6193c24a84930236096c0f6848701f60c7c141820f140a0c1c18d830f04da07fc513839484bb185c175823f092a22fc273825d0c1a060c17582ff89c20d8212ec57103072734307411381fa22c412e800b02260bac2418183047e125424988bf09ce07b421c82830042026417f880713ce273418383610e450bfe175823f092610e4010809913160cdc24d84cf06e2002c24a81ed05120a0c243825b04d207ac2418215027e083c19182fe867f13544ef42ff900e00a42cc84d513be279a0c1c25d0226120c0c1873b05fe00a43e142ff825a)))) (q (q (ReplayFast.packedGroup 6 0x90407b896703ea002421b81d101ee259c19b842d0872180c30286f7048a21bc16b802100ea02641da8058850324a4419427f800a213213ec00510b109be16e82e50f3909ae002868084cf0b744284261927e286a12ec07300d205b44dc874a84b301cc201840a848b1a2c43186f7048a1d3a129c0a306ed092622b88d0848f03c407a896b00610916034813c80a701cc0294241848221a2121c571003e120c04187408483001442a423d888607b2106c00701ee271c0af420b85de027429a88a28413001c1e24207800a19ea101c0fd0f250806031850283ff00143dc4199833207fc20f841b0aa507fe0cc8543082e14fa03cc07900b5073e0e7884505be211a089c2890225037607980dc809703d402540a180ca0282083c107048107f617684228233225c08c417181ea2742076c22501d901160b8804483470d240d1412f825e0a020f6c00b126507360e6807300d618a20eec38b07220fda0e7c2e905c6212a0e6c65b0e4a01a43fc41b982f605a20b5c7c70d7a05ac3af41ab8cd201cc41041a992ce0054033873c8307060c0d481ab071a1e4a0c1c1830b5e1e620d5c2e705be1e420d4c2ef09020b8c3cd41a59066259c345414d829a1eea0d1c29b13c100f6132803c833704c4018419789d6066c0cb8690833701cc033875482632874098868280b3257c02c41998a9a152420c853a832f01ac319418387d610520bac0830e6505be106845480330064281416b8f92120c38b415d8f92164c38b414d83ca1f4c0f087d4827b080423e800111c504c6035862a825301340b180190a2d045e051815c82270bb41ee82b081c301cc0d540df801e00ba06ec07312fd035605683bc8183076c17680be8177029418840a1813a0c4202ec0a312f5013601881b111be1d82020c88d044100ce07c80f7000500460b580e0800b00cc1a380330216001400880330afa045c05a804100de0172020c04d139a00cc0968165000a00442be8935008202ec275873d01f20dea020c033139a0014008857d0d920104121404d8066013418f409b846e0c0a026c005002200cc2be812d02ca273405080bb060e013441c82eb01360d6a05dc8a3092a25f4134842f013a0054121872301e2171c143801e81431b2436e80f9064d026e1a888f307ce0282026c0f909d50106217849500660014008857d049100ce494803300220014026805f0136160c020891d0f79010603980690081026e07880f912f2000a026c04d00660014150809b13f61ef204dc033000a0a840268011139a000c07c83e7002a10cc25684530f7e084c0f2871505d2060a019c011000a03dc026809b0176030444e831d032e0824105832f01ae00d410e825904d6054c0198169127e035400a881105ae2594123825281ab10b42178439092a008c010823f0236026416d87f511d503060088005017603dc2c189fb006a0304164805f08c6243c48880d50fda20dc0338965115a062439b40d580e601a43f9872312ca062445640c1806a27ec0088005017603dc2c18015086a10b423a84390046046c06087ed106e22b40be804b10710306008800501ee00542178495047e0b6c216811706a227ec11a80bb0b061de41b281b91085026e0268929000a004407b8583022e273436485890b0e0d441da89fb0dba08d440f807307ce0cdc09186e30dbe0b5c15682be806b0554044803480bb01b4030805f114a01743f689350e4501764e589b907e1014e07b8015086612b421a84c702620882025c3e311d1012607b8970802301241a380108093001418a8011009203040854049862a0014008850b04ba012449a802d0e7203f4441837b0ede000421d844d01e201ec2f3852d126a00b439c80fd01aa0ec449683b5061e0d3c46d82991075012618a80050022142c025825d00f6179c1b5852d106a00b407e83d102de1ce441d81ef13720a741e0816d108207c40b483e503b224fc02e85408023004408b8052802324a418a804b000a045c02487c101362734370801111de2222060c06d141a05b204dc9911069012e025831501360014096892904cd026e093804b9252045c025805393f600ba025c52d000a045c02483150f8220d42f3883f1322010c0088015085e12544c4404985e20012020c7151372000a002c0dd0226010408b80490182012c10a80050872124c4518674800b001402080530092044c13481170182012c10a866f05e6158c05a81610046008408d8099063e244c18d826111b5012e096804100a609a4005804b000a0a8c0fb823d137e254c2498439090e1dbc4c5820f029a09141b7826f094a128422f828f01be0f3429181cd0a3d012602980050082045c04d81110ce2085402482f3000a0a4410a8053131a068c2498223087213b4011409b8096045c18a809a8227045c02586730226001402581170082014c10a85ab0d2a0bcc14889530346046c21541138096045c32a80050082014c10a85ab0d2a0bcc148898d12a6068c12f84950236086c1118909056e25dc077847301d2017c1ed866502fa03c40ea81a880a7014c06ec89d0009014e08b81f701ba18640208611042a0774249804b0c3a014c19b89930c1224d40024053822e014a06ec005022e0bcc3088215047a124c243825f01c5030602080b5009b045c017404b808202d408b8054809316ac3494005808202d400240438696) (q (ReplayFast.packedGroup 6 0xc540008385046a000401c82f702920b5c1cf82ad008604bc0f883a9017900e6000814910c61814419868b10da1bdc4348849000e03dc142804302be13ac2de842d086601cc05c82590b9e121c25682c5044207e41074001862a000201bc17d01b900064948027000200dc01c8081800a1f3201cc037007207fc0004039806e00e40948000807300e40004069800a1af201cc0070072011c12b80350065011e00282e913f61f2201bc0370002011c029c0051049011e01b8001000a19f401b82a7000200e401dc007000a1ba401d82e913f6213201dc0050bde095c11f88c3092605b421c80431112215a01bc0350002001401b87e90002001401b803903ae0f8c4fd81f10356011a01bc001006e03d401980050cb500de4fd8001007207c401b803b007f001433c403b83e2001c0028967086a11943fc81d707c6150409985cf114e046c183833501de039406b403785d20f8401b854b0a8a085432d80cd03ae150201bc007077100060138035007200043eb803107c6193401987bb000e16ec0438967114e10d419b84c70fb20d7418380d702b6054c4fd816912ca026c0a64001804e000437980010c2a00dc4e580010c2a00dc11a80f70072022401e89b90db61bbc351800707c201a44da88a10a2a0b7c19b83f30de20ab437a4037807200c407a81d7000200dc17c8031011624d415d803b04be020413a86a300ce14440bc81c4806f00e401881f1007e00dc0cd403f87c6011a01bc2130de21b6c0f086ee800300044178037042600fc0e580010d0e20bc01b85fd042600fc1a1824510d500fe343803101e60a941a1811b10d608dc0ac4001806e00fc4e58037007e00042b686830cee091406a8688800300dc01f808908c600e407b8001105617dc0bd81be800303dc044821305ee0f840298735051601a4282851503660002029c0f712ce10b421c89210112118c17b82d5019e079c0f18168807f084c01c82f700620f8c01f81950cc60aec01d821b11520e8c1fa83cf116e02b425f81b9033100fe01c803103ae07c40cd8046806f00fc01b885f006e00fc01c868310562174003815f086a10b423a8439097200843a380990282014c059814b006205f40b8405983e2061c1f9403f806a00fa029c08908c600f40c3814107e617740a8840d00a610141d9816880a7031407280b2807f00e401f803103ae0f9415181f10262011e0a38514808b0a8c098813d036e12a4257847d086e1124315403f89b201d42978265121e0cc40b482610152257c13b830f089500e6013831503ca00e402c8201000a00fc42c8005058602d417b868110a203dc0ba81a4807f0164002885900b200e410080050112084c340874501ee01a408185048073080402c84eb007e08a401c800510a100e60028859000a03d40298038807f016413e803f00b2001434080590402084c16184eb01ea06a42178495000a02d43a2885100ce08fc045804709f100fe02c8201000a0a8c11a885904260a8c0cb81f1000a13ac16180b507ce13dc28a84ff09ea030c064851d0a8200fc02281d3088a137c22883f9014e09c4145854713e607042aa82cf059a22ec42d403987ce00e430983970cfd0696299804709f50166013831500b105ee1a186ee8003022406780990422000424240d583ee1854109817b0c5502ae109819a80b30794345805901aa21b443788630dee03dc44e83431065016606a820103ca21b443788490d161bdc19b81f7103e0164018828b01561d3a0bdc28b00b103b60fb805881ab0d2c06a820103ca21b443188490d161bdc07b889d03e6069206ac2a301d900e617b88af04c6050c13c821d13aa00e406a888a81db080417b81bd01da22bc1318143043a275406a8169007305ec01c40ed84020bdc0de80ed048b0224231804281db080411a82371176084c07680f102b2046c419868b054a1bda0acc34b12d222b201ec159007908f6002867e84030c54004413d8f7619ac39a86db01e604f20dac0830005002600481e4825300143254009925200240948005105104a649488330013002413e8128801304a41008241001206d404a84eb01ea041401389ab0162045c28c41b5825206d400282410d02001c1c082e501f906d60da81290403001437641b58012272c0948241036a09ac27580f5000a001c009842d08fa1d120dac129001213ac13588ff013202e20bac2bb04be06d2094c86d02ea002412087990dee028c1008247012a00c40b1804d138a04a2100c175005d04a6058874f025208020bac0090482009c34586f7000e057c2168439004212e404c88ff0e9d00260ba800904f905d6004886c829f1b642b8848302ea1fa2004c14f0482002411e8245000a1b9c00287871272028c249843908fe00944d0884e847b053c1208009004e03f42b88005139a09a4365414f9252053c41941bf808621820c9c1f5047a11fa0a7c8630482002412286f7050a07d40058059050200c40c9828305c2028c48f843b087e086425a8335059606fc0508083029e23343a6859f12c90a0e3cb85ad00850a060fa828500b2094c3cb85ad0582130a122c027001300244948241048a0554133c0050cd1055607b800510420b7414283650bb6096424a80fd0fd210bc0aa8141002a01a43994245801209041358007000a099c1c0400980121a2a02cc23d11110026431802f0502) (ReplayFast.packedGroup 6 0x47e00185f8823b000c2d6410b8006163a083c00310c903f6001886c81ef000c3ca40f380061f5a077c0030f75039e00187d881cb000c3e940e380061a0a070c00310bd0376001886281af000c42e40d580061a12067c003105d0336001882a8197000c41640c980061df2062c0030bc1030e0018830817b000c43340b98006218205bc0030fa902d600187608167000c3c840ad80061cd2055c0030d4502a6001874a814f000c3a6409b80061d22044c0030e8d021e0018718810b000c33b408180061f1a03dc0030cd501d6001864c80e7000c2b6406980061bd202ec0030d5d014e00186ee8093000c2c640458006185201fc0030de500ee00186f68073000c35f403783220bd2008c00300021d82002c00101bd000e18a8011025a000406f8003000a1ba401c803b022a2524001816d002204b4000803f008a0bac01b4045847e127422d80030022001413f805d10a500fe4a48003000a09fc241899f010a1d0a01cc011025a01ea008c01100060202008c011000600fc28586e9002200fc2858039000e000c022827f00de082442c4045816a24d44e583130e860274242403f805200ee001803a807303f4016800300021d92008c04900a6000e00180730072004400280070a121b9c491800504121bb201cc011000a012436c4025825a0112008c003001e01140018005002200b407e802512ce10d421784c7092a228c093831f060e11bc42d402581f200b407e8007000a23c41778509112a017c4e6891d0ff1004600180050092049c18f8827060e0cdc01680fd00ea03e44e687e88007004404480030072000407e80050dce15c44e686ca8023000c01c8068800700e400080030022021c04480a701fa026c0518939092610e4012811b000a041445c88cf01ce027c0d7803e8137026c07e40a780f60d0404dc0050486212a044c9490021021e0438003007209a400287ca810f00e403d403f800203f442787ff0ae21f3a01cc02900230114085801104d2021a01ac07f123500461038003800600d40008161007207d407e80890022001401f809b0b1615c436580a700861baa053c00101fa00142b886cb1382020c350409b800203f400281610ae2026c4e685cb09861ffa04dc00103d603f201fc00101fa004400281610dce17ac04d823f0936124c2328439014e213c4678043007d029e08f894311da02743fc80830e7d026e00080fd000a281a008c011000a1af404d800101fa0bac0b5899f092a22fc27381b5056a07e41b0409b800a000407e82eb04760574042c49300fa10e40424089806a0116000802e807f046c47687f88073000402480fd007200fc0028669000a01240a7403f809207fa01ac029006900e60248038806b04b40b28003009208d4002802d011203f401f86130aca0bac02289f1076a120c31489b90b9a196c11e83e701360cdc11f81f90069026e07e82eb000a0ad425684991379011600285650c2603f409681651136164c24a84930c5227c4273843913720ed4011865b0b9a046c1f3823d06b203c446d80e8800722f40228003005d01164e5804481170d544ff8204808b00a400180fd000a184c32d89350c52011434040898092099a001c049005a000a043c0050c2501ee00080fc80eb0d5c26484c7086e126c4aa8015016e08fa024c04900e703f4025c02d0001012645880b5068e00ba023c3a302ed00261c28008808b018c0ec820a8083245409b81068077001433e403784de21c201ac4db06a900ce4f5811f0992119c476401380e20b8400940178386071c462401381460fec23f4011800a1f22000c00300021344195814301962292001c00300221ee40018011000a1eea001c027006a0c540098003002204a400380050f9a00cc248401380060854008864b0006004400382150f9a00cc12b804703c9000e00880030c9a1f5c019801313f61f4a009c00700e60f9c00b88a1086a10b42198217098e121c256840b05661f1c1ae82db049607e4071401193f6009c0088013006e00e60028820806f004400980050cd20c5401b800100260c5403d8235002200140aa88231052225c17483e10ef206343994037870a0002009c035062a00dc0088001000a08d40a486790dce17ac4268045000e004c1c084cd109e07c442881cf13e20ab416b83a9072900de0088005046a011401c81cd006e196c00383ed112900de002800102920ed401b867d0076216201bc00503ea0f9c01b81230aca184c314867b00160a2c17b894d0cfe0b5c15680bd025d00de1f389a9006e0102022c8c302da03dc32d403989b2095403a83a71196084c0088005000205241c282d7072a15942f985ed03c2172a01bc5cf03f20122008c027062a004436d866b000200e41c2882f105603dc2f08149008600c40eb80731102005408d8435115a11d401b4011862a004430a800100720e1433b8687046a1a0c2b681490696010c01881d701ea220408d88ad02fa011434282f7112e02ac192804b027e11c2022c0450312286a008c315000e000401c8385010e217c37780f702be0a941a5843502360474232847501de0d9c0be803103ae0f8c0b8813500220832043c00100720e140a4808704ba1bcc2fe8449086a10b423a843900860d2c01180310236234c06e4087800e03dc1f080130b9e10d4183847501ae052c04380350061021e0eb80e08073))) (q (q (ReplayFast.packedGroup 6 0x2a419b89eb00ae00c408480ac8013005c01182c300360084015843f096a029405d80088057250c000811680471704010801b011e00c400980550b36036a010c01b0042023c041810901e6021c07781f500460042010c0170062008439880f28043005c015808700fa000405a802102ce02da015c001003602d401181f70101008e19b8170804324ec4b9401b802e006c0538021004602f2010c0170036029c0018143004200bc015813d00e226e4018402f80be005c0018143020a230404f821f039204aa010c021002e000c0a1802906a2005c00d80a7024604d400181430546039c017813d00ee01e408288c10062087c1f380f511ce141c02388b8805f005c00d80a70006050c12981788043005c00181430036029c15c81528037005c00181431162005c0618021027a000c00d81428043005c00180210285008e00b81230046003400b8186803707d4032809d0035003e0068029001e00340a782a713e2041403f89e7061e0c6c1ca88db0316239a007c00d002e00a4398400d8006012c099812f005e003409d876f026100360258003001e04fc115807b002e050c099843f08b210ec22688bf05da07d40018147028204ec098817b05160274157881d001a044c05f82b1049e093419e838702fd00be001804b026604bc176803100e20f9401e843b087e22fc239845905620a2c098802f000604bc01883e5009604cc0ec80710066003c09f8101035a0264462817d034e052c06c403d807a005c0018143111201d201ec0030066003c09f82a30202005c1c1832d06c6077419440338006003c18b813e801f000c025800f010a01ec00b814313e201cc0a48133115e134410e821f060e0c3418c812f06a20a8c001800b1426130426282d3094e0a2c098813b031e016401883d907fe07f2007c003007a0a2c098804b001e000c1458131002e08c4039814902d20f040f78139122d003e00b8003028604cc03a8033001d00f600b8003028600f403a80ed010900f600181f5002e050c0f68443007a04c40398022807b000c025876f026500860158000800f04b40004003800a005c0018123000e030c44e804b017204f41e88023014d001e00b8003024600140038023014e00b4441813c801f00f40184003800a00b40018021000a003c044814d004704b40b280fb02e9003e0018005025a059407d800f023a05d406d400f800a0c7c18380fb000604b40b2806f139a2394018800f004608ac035843b085e1124062805b0159008e0968165029e056c054400f81f20fa404d4003800a0c7c07d80d3074a0084096816511ca000c4f8800f060a019a007c005029a0a2c028802d0239000e4e680310042000c0a6811f015e04a2001c04f001e00144e68003006203ec472802d012e02c40a888a50a0203e40b5804d019e08e407b4021800a04b40b2800f126a00b44e581550082001c224842d08720ed401080430046026417989f102360b54033c8db122501064e58031000a00b449a889d015a03243b7843b085e019c1178040818327340184079830a040c234807911b6055c069406788f6019c22480ce81770a1440040af83be0b7c0b640a18236043204dc33701f22212035c8e11229016e08089190465015603580ba80a30274010843b089a220c0308050809b1e8c0c48870802f049c000812701be005a021c00f02a205542424017802e049c000401982c606c400c401d81de032406780cb0146273401883771292033200bc3150086049c00b805480370c444cc8170802f005c00e801b01ed007616b88bd13e2006c08a80a901c2053c15383b501420e540be81f10345006e45e81150062056402681f102c603740c6851301e2006c08c4017911e02bc03e80d10cae016c00b811d0039016e0a7801d803a245a00bc07d01a2195c44780af053a01f402d88bd13720ed400b8031003a245c0bb80dd029a0134038851280ff14ac48b405783ea0742021c315008500f603f803d00ad010e0ca80430052065c0a8809b020e03dc05480f301c201940b7815d01f9026e0cb80b102a2026c0af82fb030601340b1851a8137065c0a88191013602dc06b80c1048106460cb89cd006206441298973033e021a0c8c1590062064407241979376092c0cb810701ee03cc07080a305c2020c0188071049225ea0cbc07d074e0bec0c18059010600c4026816301ba14f2021c19501c603540a48073026604fc0cb88bf12e6010c0184197814610ec0104195929201520c8c0f503aa063601881f102c60374298415f8582047402140198032145a0aec0a3138505460ae815e828b00a407140dd87c60f9c06e405780fe05440688185028a015c1c7819d0955005e00b807d11ed06261e88756818301941d684570181061e03e8167813e08c4095414580fe0614068842702ce05120bdc06500de04c20aec09d02b905e6041803082eb09cc48b4171801a10ec3b7416b834205aa03cc29f00f105b64a0822682d70404182838882c3026436b811682bf045c101415d8146026a0adc27302d1000e001819a809b000c026415980060da20aac00304f5054e001886a829f000c2fe414d800617da018c003006105260018568828f000c2b3414380061a220a0c0030ad504fe0018686827b000c3cb4135800617fa099c0030c7904c6001862a825f000c345412980061812091c0030c01) (ReplayFast.packedGroup 5 0xc40298297021e00d2004c12700d1001e001802d00b9000e0018007001204b400080b3001a005c05c81bb0181002600480250005002645e800b002e02f4001812d001600340008203012a06ec00f40038006002400580b68007000c07f800e8013003c45e8003800601d4008800f0016003400180d505e602140048133002601ec12f8935123a04c413c812f01261dbc1368031087610f41f184e704b6122450a820f03f60034008800f05e60cdc07d831f01a60c1c50a808b07b60f8c3338031043e06bc5054013913a003a004c011001e002c00180d505e601cc0b2800d066e002408d8125002607a4097813706ea05a41ff83c10331004e004811b0b860044001800d01f600c409783e3098e243450a400981f6000c00580d500e6059400782f30a6e03a41ea8223043e0d34128800912960c9401b4011802e000c0a1800f002e002c45e80bc801f001c072800700060512005c00f116200640078007001600a4072400b801e0064161800d002e002c013809100520044073808701de0cdc14681f5043212cc009400f8032003400b80070006002c0a180e300ea0cdc49a802d113a04c4099807b051a07d410c84b3001d00660038003003222c444e80e280330064096800d002e001c001814301c601ec49a80010262006c0994019825a0b0c0068351000e000400e80190146058405940198056006449a8022803300ac0108095003100860068017000e02e400d808880330b0c09680010162003400b803101ea00840538063003100ae0968001000e25240594023800e005c05c8179004306ec006401b851a064a009c35f03c9003e1af812e801b003c00380e10006252409f400985f20232003c3150012000c04281f7001a0354003801b045a04fa003c0030012003406a800702660b84051828500360a8c005812f05f6100405d84b3096e12ec45f84e7099e12c4221847f002604fc19b83e1120e05cc5098219084204841ce849f09e5004e00d80090006003400380d5026604bc20080a3017612dc25d8443002612c409881fd01d600c2009c0030266028406a40078012000c098800d01aa006c003811b001e04fc009807b124e092c0978173091e241a009c01b066e046c0018009001a0354142800b03ea122c2678907025d003e08880170e61001e0018009001a035400d80170546245409f800700ea12f448985370062089420783e7025e07c420082df0a9e031c1be40098052003c00480210036020c23b8030801f0004004800f0042006c04182b90062041c00980f68013008400d89cd006211dc0078009002e1cc408340098042006c005802b0876110c27380230012)) (q (ReplayFast.packedGroup 2 0x2402983e1139a00c40f8816301ea01c42984009800600144a48044800b0014003c003000e0c5401f40078016000c0048435000e00a400a80448017000c01480450216012407c8181006100260018029008a002407c80c08013131c2718003066e0022003c00300520114003810b00920184036806f0156) (ReplayFast.packedGroup 0 0xc01d8003000a011418a803f000e000402e803903b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15892 : (runProg 6 (evenMask 217) (s15892,get4 s15892 0) p15892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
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
  intro h4 h8 h18 h38 h39 h56 h68 h74 h82 h85 h104 h108 h116 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u10 := (R u74 Z459 74)
  have u76 := (R u108 (R u74 (R u68 Z606 68) 74) 108)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u84 := (R u116 (R u82 (R u68 Z1031 68) 82) 116)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R (R (R (R u68 (R Z191 u66 66) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z193 u66 66) 68) u76 76) u84 84) u100 100)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have good : Claims4 f s15892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7704 u99 99) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1734 u38 38),Z3219,(R Z6624 u104 104)⟩,⟨(R u74 Z704 74),(R u108 (R (R Z2275 u76 76) u100 100) 108),Z3633,(R (R Z7008 u99 99) u128 128)⟩,⟨(R u85 Z1125 85),(R u57 Z2499 57),Z5058,Z7295⟩,⟨(R u85 Z1475 85),(R u116 Z2892 116),(R Z6122 u71 71),Z7450⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u8 8) u39 39),(R Z7735 u99 99),(R (R (R Z322 u3 3) u8 8) u39 39),(R (R (R Z322 u3 3) u8 8) u39 39)⟩,(R u101 Z1895 101),(R Z3285 u56 56),Z6917⟩,⟨Z729,(R u101 Z2322 101),Z3718,(R (R Z7059 u71 71) u99 99)⟩,⟨Z1167,Z2594,(R (R Z5380 u84 84) u100 100),(R Z7342 u128 128)⟩,⟨Z1512,(R u121 Z2975 121),Z6302,(R Z7478 u128 128)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R Z7767 u128 128),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3388,Z6943⟩,⟨(R Z803 u8 8),Z2381,Z3810,(R Z7112 u71 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u101 Z2732 101),(R Z5748 u56 56),(R Z7365 u99 99)⟩,⟨(R u27 Z1572 27),(R u116 (R u108 Z3098 108) 116),Z6482,Z7649⟩⟩,⟨⟨⟨Z673,(R Z7806 u104 104),Z673,Z673⟩,(R u108 Z2157 108),Z3545,Z6987⟩,⟨(R (R (R Z1013 u4 4) u18 18) u52 52),Z2439,Z3866,(R Z7134 u71 71)⟩,⟨(R u91 Z1378 91),Z2792,Z6058,(R Z7426 u104 104)⟩,⟨Z1634,Z3172,(R Z6540 u104 104),Z7680⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7710 u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R (R (R Z1761 u66 66) u97 97) u100 100),Z3257,(R Z6885 u71 71)⟩,⟨(R u74 Z709 74),(R u37 Z2284 37),Z3645,(R Z7014 u104 104)⟩,⟨(R u85 Z1129 85),Z2558,Z5120,(R Z7299 u104 104)⟩,⟨(R u85 Z1487 85),(R u121 Z2931 121),(R Z6132 u71 71),(R Z7456 u99 99)⟩⟩,⟨⟨⟨(R u72 (R u68 Z391 68) 72),(R (R Z7740 u99 99) u128 128),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,(R u101 Z1936 101),Z3327,(R Z6923 u99 99)⟩,⟨Z753,Z2342,Z3742,(R Z7071 u71 71)⟩,⟨(R u85 Z1189 85),(R (R Z2646 u83 83) u99 99),Z5430,Z7347⟩,⟨Z1524,Z2998,(R Z6316 u99 99),Z7633⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u44 44),(R (R (R Z7775 u99 99) u104 104) u128 128),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R (R Z2112 u73 73) u97 97),Z3437,Z6972⟩,⟨(R u72 Z817 72),(R Z2404 u39 39),Z3817,(R Z7118 u71 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u101 Z2740 101),(R Z5847 u56 56),(R Z7372 u104 104)⟩,⟨(R u91 Z1590 91),(R u57 Z3118 57),(R Z6498 u99 99),(R Z7654 u99 99)⟩⟩,⟨⟨⟨Z680,(R (R Z7811 u104 104) u128 128),Z680,Z680⟩,(R u74 Z2161 74),Z3564,(R Z6992 u99 99)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z2449,Z3880,(R (R Z7142 u71 71) u99 99)⟩,⟨(R u91 (R (R Z1393 u75 75) u83 83) 91),Z2805,(R Z6070 u104 104),(R Z7433 u128 128)⟩,⟨Z1646,Z3181,(R Z6566 u128 128),(R Z7688 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u8 8) u38 38),Z7721,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R (R Z1788 u3 3) u39 39),Z3265,(R Z6891 u71 71)⟩,⟨(R u74 Z715 74),(R u101 Z2304 101),Z3670,(R Z7026 u128 128)⟩,⟨(R u82 Z1134 82),(R u82 Z2577 82),(R Z5144 u56 56),(R Z7306 u128 128)⟩,⟨Z1496,(R u121 Z2939 121),(R Z6157 u71 71),(R Z7462 u104 104)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z7746 u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u101 Z1940 101),Z3375,Z6930⟩,⟨(R (R Z772 u71 71) u75 75),(R Z2353 u38 38),Z3750,(R Z7076 u71 71)⟩,⟨(R (R Z1224 u8 8) u56 56),(R u116 (R (R Z2698 u84 84) u100 100) 116),Z5462,(R Z7352 u128 128)⟩,⟨Z1533,(R u57 (R u27 Z3015 27) 57),Z6340,Z7638⟩⟩,⟨⟨⟨Z640,(R (R Z7786 u99 99) u128 128),Z640,Z640⟩,(R u108 Z2144 108),Z3460,Z6977⟩,⟨(R u82 Z927 82),Z2429,Z3825,(R Z7123 u71 71)⟩,⟨(R u74 Z1345 74),Z2753,(R Z5869 u56 56),Z7385⟩,⟨Z1606,(R u121 Z3138 121),(R Z6503 u104 104),(R (R Z7659 u99 99) u128 128)⟩⟩,⟨⟨⟨Z687,Z7834,Z687,Z687⟩,(R Z2195 u44 44),Z3598,Z6998⟩,⟨Z1095,(R Z2458 u44 44),Z3891,(R (R Z7147 u71 71) u104 104)⟩,⟨(R u27 Z1400 27),(R (R Z2827 u39 39) u56 56),Z6090,Z7438⟩,⟨(R Z1656 u128 128),Z3204,(R (R Z6598 u99 99) u128 128),Z7694⟩⟩⟩,⟨⟨⟨⟨(R u72 Z287 72),(R Z7726 u128 128),(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3271,(R Z6896 u71 71)⟩,⟨Z724,(R u101 Z2313 101),Z3692,(R Z7035 u128 128)⟩,⟨Z1141,(R u116 Z2581 116),(R Z5218 u56 56),(R Z7335 u104 104)⟩,⟨Z1504,(R u57 Z2950 57),Z6245,(R (R Z7467 u104 104) u128 128)⟩⟩,⟨⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R Z7758 u128 128),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76)⟩,(R (R (R Z2032 u38 38) u39 39) u56 56),Z3382,Z6936⟩,⟨Z783,Z2377,Z3756,(R Z7107 u71 71)⟩,⟨(R u72 Z1243 72),(R u37 Z2706 37),Z5656,Z7359⟩,⟨(R u27 Z1554 27),(R u121 (R u91 Z3041 91) 121),(R Z6462 u104 104),(R Z7643 u99 99)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7795 u99 99) u128 128),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u74 Z2152 74),Z3472,Z6982⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z2433,Z3854,(R (R Z7128 u71 71) u99 99)⟩,⟨(R u74 Z1352 74),(R (R Z2777 u38 38) u56 56),Z6053,Z7395⟩,⟨Z1622,Z3155,Z6528,(R Z7665 u104 104)⟩⟩,⟨⟨⟨Z700,(R Z7841 u128 128),Z700,Z700⟩,(R u108 (R (R Z2271 u76 76) u100 100) 108),Z3616,(R Z7003 u99 99)⟩,⟨Z1115,(R u108 Z2474 108),(R (R Z4917 u56 56) u76 76),(R Z7160 u71 71)⟩,⟨(R u91 Z1421 91),Z2855,Z6096,(R Z7443 u128 128)⟩,⟨Z1726,(R Z3208 u128 128),(R Z6612 u104 104),(R Z7699 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7706 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1735 u38 38),Z3233,(R (R Z6626 u104 104) u128 128)⟩,⟨Z705,Z2276,Z3635,(R Z7010 u104 104)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R u121 Z2516 121),Z5062,Z7296⟩,⟨Z1476,(R u116 Z2898 116),(R Z6126 u71 71),Z7451⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u8 8) u39 39),(R Z7736 u99 99),(R (R (R Z323 u3 3) u8 8) u39 39),(R (R (R Z323 u3 3) u8 8) u39 39)⟩,(R u101 Z1896 101),(R Z3288 u56 56),Z6920⟩,⟨Z733,Z2329,Z3719,(R (R Z7060 u71 71) u104 104)⟩,⟨Z1168,Z2606,(R (R Z5381 u84 84) u100 100),Z7343⟩,⟨Z1516,(R u121 Z2979 121),Z6306,Z7480⟩⟩,⟨⟨⟨(R u27 Z531 27),(R Z7768 u128 128),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u57 Z2067 57),Z3390,Z6944⟩,⟨(R u72 Z805 72),Z2382,Z3811,(R Z7115 u71 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u101 Z2734 101),(R Z5749 u56 56),(R Z7367 u99 99)⟩,⟨(R u91 Z1580 91),Z3105,(R Z6490 u128 128),Z7650⟩⟩,⟨⟨⟨Z674,(R (R Z7807 u104 104) u128 128),Z674,Z674⟩,(R u108 (R u74 Z2158 74) 108),Z3546,Z6989⟩,⟨(R (R Z1014 u4 4) u52 52),Z2443,Z3868,(R Z7135 u71 71)⟩,⟨(R u91 Z1379 91),Z2801,Z6064,Z7428⟩,⟨Z1635,Z3173,Z6548,(R Z7681 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7711 u104 104) u128 128),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z3259 u128 128),(R Z6886 u71 71)⟩,⟨(R u74 Z710 74),(R u37 Z2285 37),Z3661,(R (R Z7015 u104 104) u128 128)⟩,⟨(R u85 Z1130 85),(R u116 Z2568 116),Z5131,Z7301⟩,⟨(R u85 Z1488 85),(R u121 Z2932 121),(R (R Z6136 u71 71) u99 99),(R Z7458 u99 99)⟩⟩,⟨⟨⟨(R u72 Z393 72),(R Z7742 u104 104),(R u72 Z393 72),(R u72 Z393 72)⟩,(R u101 Z1937 101),Z3337,(R Z6924 u104 104)⟩,⟨Z754,Z2345,Z3743,(R Z7072 u71 71)⟩,⟨(R (R Z1199 u71 71) u83 83),(R u116 Z2684 116),Z5436,Z7348⟩,⟨Z1526,(R u57 (R u27 Z3003 27) 57),(R Z6318 u104 104),(R Z7634 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z589 u4 4) u10 10) u44 44),(R Z7782 u99 99),(R (R (R Z589 u4 4) u10 10) u44 44),(R (R (R Z589 u4 4) u10 10) u44 44)⟩,Z2117,Z3439,(R Z6973 u99 99)⟩,⟨(R u72 Z818 72),(R Z2406 u39 39),Z3818,(R (R Z7119 u71 71) u99 99)⟩,⟨Z1307,(R u101 (R u85 Z2742 85) 101),(R Z5848 u56 56),(R Z7374 u104 104)⟩,⟨(R u91 Z1591 91),(R u57 Z3123 57),(R Z6500 u99 99),(R Z7655 u99 99)⟩⟩,⟨⟨⟨Z681,(R Z7815 u104 104),Z681,Z681⟩,(R u74 Z2163 74),Z3568,(R Z6993 u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2450,Z3881,(R (R Z7143 u71 71) u99 99)⟩,⟨(R u27 Z1396 27),Z2806,(R Z6071 u104 104),Z7434⟩,⟨Z1653,Z3192,(R Z6580 u99 99),(R Z7689 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z7722 u128 128),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R (R Z1791 u3 3) u39 39),Z3267,(R (R Z6892 u71 71) u99 99)⟩,⟨(R u74 Z716 74),(R u101 Z2307 101),Z3689,Z7028⟩,⟨Z1136,(R u116 Z2578 116),Z5146,Z7332⟩,⟨Z1501,(R u121 Z2941 121),(R Z6158 u71 71),(R Z7463 u104 104)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z7747 u104 104) u128 128),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u101 Z1941 101),Z3376,(R Z6931 u128 128)⟩,⟨(R (R Z775 u71 71) u75 75),(R Z2354 u38 38),Z3752,(R Z7079 u71 71)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u116 (R (R Z2699 u84 84) u100 100) 116),(R Z5490 u56 56),(R Z7353 u99 99)⟩,⟨Z1541,(R u121 (R u91 Z3029 91) 121),Z6450,Z7640⟩⟩,⟨⟨⟨Z642,(R Z7788 u99 99),Z642,Z642⟩,(R u108 Z2145 108),Z3463,Z6979⟩,⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u84 84),Z2430,Z3830,(R Z7125 u71 71)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z2758,(R Z5870 u56 56),Z7386⟩,⟨Z1608,(R u121 Z3144 121),(R Z6504 u104 104),(R Z7661 u104 104)⟩⟩,⟨⟨⟨Z691,Z7835,Z691,Z691⟩,(R u108 Z2197 108),Z3599,Z6999⟩,⟨Z1109,(R u108 Z2462 108),(R Z4287 u84 84),(R (R Z7149 u71 71) u104 104)⟩,⟨(R u27 Z1402 27),(R (R Z2829 u39 39) u56 56),Z6092,Z7439⟩,⟨(R Z1658 u128 128),(R Z3205 u128 128),(R (R Z6600 u99 99) u128 128),Z7695⟩⟩⟩,⟨⟨⟨⟨(R u72 Z288 72),Z7730,(R u72 Z288 72),(R u72 Z288 72)⟩,(R u101 Z1889 101),Z3274,(R Z6898 u71 71)⟩,⟨Z725,(R u101 Z2316 101),Z3694,(R Z7036 u128 128)⟩,⟨Z1148,(R u116 (R u82 Z2582 82) 116),Z5261,Z7337⟩,⟨Z1505,(R u57 Z2951 57),Z6246,Z7474⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z7760,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R (R (R Z2033 u8 8) u38 38) u39 39),Z3384,(R Z6937 u99 99)⟩,⟨Z793,Z2378,Z3757,(R Z7108 u71 71)⟩,⟨(R u72 Z1247 72),(R u37 Z2708 37),(R Z5734 u56 56),Z7360⟩,⟨(R u27 Z1558 27),Z3052,(R Z6464 u104 104),(R Z7644 u104 104)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7796 u99 99) u128 128),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u108 Z2154 108),Z3475,(R Z6983 u99 99)⟩,⟨(R (R u82 (R Z935 u66 66) 82) u84 84),Z2435,Z3861,(R (R Z7129 u71 71) u104 104)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z2778 u38 38),Z6054,Z7423⟩,⟨Z1626,Z3158,(R Z6530 u128 128),(R (R Z7666 u104 104) u128 128)⟩⟩,⟨⟨⟨Z701,(R Z7842 u128 128),Z701,Z701⟩,(R u108 (R Z2272 u76 76) 108),Z3619,(R Z7004 u99 99)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R (R Z2485 u104 104) u128 128),(R (R Z4962 u56 56) u76 76),(R Z7161 u71 71)⟩,⟨(R u91 Z1424 91),Z2856,(R Z6098 u128 128),(R Z7444 u99 99)⟩,⟨Z1728,Z3209,(R Z6618 u104 104),(R Z7700 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z7707 u104 104),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R Z1737 u38 38),Z3236,(R (R Z6628 u104 104) u128 128)⟩,⟨Z706,(R u37 Z2278 37),Z3641,(R Z7011 u104 104)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z2537 u81 81) u97 97),(R Z5098 u56 56),Z7297⟩,⟨(R u85 Z1481 85),(R (R Z2909 u104 104) u128 128),(R Z6128 u71 71),(R Z7452 u128 128)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),(R Z7738 u99 99),(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,(R u101 Z1901 101),(R Z3290 u56 56),Z6921⟩,⟨Z739,Z2332,Z3721,(R Z7065 u71 71)⟩,⟨(R u85 Z1176 85),(R Z2616 u52 52),Z5428,(R Z7344 u99 99)⟩,⟨Z1522,(R u121 Z2981 121),Z6308,(R Z7482 u128 128)⟩⟩,⟨⟨⟨(R (R Z586 u4 4) u10 10),(R (R Z7770 u99 99) u104 104),(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,(R u57 Z2076 57),Z3432,(R Z6945 u128 128)⟩,⟨(R u72 Z811 72),Z2389,Z3814,(R Z7116 u71 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u101 (R u85 Z2736 85) 101),(R (R Z5784 u56 56) u100 100),(R (R Z7369 u99 99) u128 128)⟩,⟨(R u91 Z1584 91),(R u57 Z3112 57),Z6494,(R Z7651 u128 128)⟩⟩,⟨⟨⟨Z675,(R Z7809 u104 104),Z675,Z675⟩,(R u108 (R u74 Z2159 74) 108),Z3550,Z6990⟩,⟨(R (R (R Z1015 u4 4) u18 18) u52 52),Z2444,Z3875,(R (R Z7136 u71 71) u128 128)⟩,⟨(R u91 Z1383 91),Z2802,(R Z6068 u99 99),Z7431⟩,⟨Z1643,Z3174,Z6558,Z7685⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7718,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R (R Z1763 u66 66) u97 97),(R Z3260 u128 128),(R Z6889 u71 71)⟩,⟨Z713,(R u37 Z2291 37),Z3663,Z7024⟩,⟨(R u85 Z1131 85),(R u116 Z2570 116),(R Z5138 u100 100),Z7304⟩,⟨Z1489,(R u121 Z2935 121),(R (R Z6138 u71 71) u104 104),(R Z7459 u99 99)⟩⟩,⟨⟨⟨(R u72 (R u68 Z396 68) 72),(R Z7743 u104 104),(R u72 (R u68 Z396 68) 72),(R u72 (R u68 Z396 68) 72)⟩,(R u101 Z1938 101),Z3372,Z6926⟩,⟨Z760,(R Z2350 u38 38),Z3746,(R (R Z7073 u71 71) u99 99)⟩,⟨Z1201,(R u116 (R (R Z2696 u84 84) u100 100) 116),Z5447,Z7350⟩,⟨Z1527,(R u57 (R u27 Z3012 27) 57),(R Z6320 u104 104),(R Z7635 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z591 u4 4) u10 10) u44 44),(R Z7784 u99 99),(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z591 u4 4) u10 10) u44 44)⟩,Z2122,Z3443,(R Z6974 u104 104)⟩,⟨(R u72 Z823 72),Z2420,Z3823,(R (R Z7120 u71 71) u104 104)⟩,⟨(R (R Z1331 u10 10) u18 18),(R u101 (R u85 Z2745 85) 101),(R Z5849 u56 56),(R Z7375 u104 104)⟩,⟨(R u91 Z1592 91),(R u57 Z3124 57),(R Z6501 u104 104),(R Z7657 u99 99)⟩⟩,⟨⟨⟨Z685,(R (R Z7816 u104 104) u128 128),Z685,Z685⟩,Z2170,Z3589,Z6995⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z2451,Z3886,(R (R (R Z7144 u71 71) u99 99) u128 128)⟩,⟨(R u27 Z1397 27),Z2819,(R Z6072 u104 104),(R Z7435 u99 99)⟩,⟨(R Z1654 u128 128),Z3193,(R Z6584 u99 99),Z7691⟩⟩⟩,⟨⟨⟨⟨(R (R Z271 u8 8) u38 38),Z7724,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1819,Z3268,(R (R Z6893 u71 71) u104 104)⟩,⟨Z717,(R u101 Z2310 101),Z3690,Z7029⟩,⟨(R u82 Z1138 82),(R u116 Z2579 116),(R Z5188 u56 56),Z7333⟩,⟨Z1502,(R u121 Z2945 121),(R Z6159 u71 71),(R Z7465 u104 104)⟩⟩,⟨⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),Z7756,(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76)⟩,(R Z1957 u104 104),Z3378,Z6934⟩,⟨Z777,(R Z2355 u38 38),Z3754,(R Z7080 u71 71)⟩,⟨(R (R Z1227 u8 8) u56 56),Z2700,Z5591,(R Z7354 u104 104)⟩,⟨Z1544,(R u121 (R u91 Z3038 91) 121),Z6454,Z7641⟩⟩,⟨⟨⟨Z643,(R (R Z7790 u99 99) u128 128),Z643,Z643⟩,(R u108 (R u74 Z2147 74) 108),Z3469,Z6980⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u84 84),Z2431,Z3835,(R Z7126 u71 71)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R (R Z2774 u38 38) u56 56),(R Z5871 u56 56),(R Z7387 u128 128)⟩,⟨Z1620,(R u121 Z3149 121),Z6522,(R Z7662 u104 104)⟩⟩,⟨⟨⟨(R u74 Z698 74),(R Z7836 u128 128),(R u74 Z698 74),(R u74 Z698 74)⟩,(R (R Z2222 u75 75) u99 99),Z3603,(R Z7000 u128 128)⟩,⟨Z1110,Z2465,(R Z4713 u56 56),(R (R Z7150 u71 71) u104 104)⟩,⟨(R u27 Z1403 27),(R (R Z2830 u39 39) u56 56),Z6093,Z7441⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3206 u128 128),(R Z6606 u104 104),(R Z7696 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z289 72),(R Z7731 u128 128),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u101 Z1891 101),Z3277,(R Z6899 u71 71)⟩,⟨Z726,(R u101 Z2317 101),Z3696,(R Z7053 u71 71)⟩,⟨Z1154,(R u116 (R u82 Z2583 82) 116),(R Z5308 u56 56),Z7340⟩,⟨Z1506,(R u57 Z2954 57),(R Z6262 u104 104),Z7476⟩⟩,⟨⟨⟨(R (R u74 (R Z511 u66 66) 74) u76 76),(R Z7762 u128 128),(R (R u74 (R Z511 u66 66) 74) u76 76),(R (R u74 (R Z511 u66 66) 74) u76 76)⟩,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z3385,(R Z6938 u104 104)⟩,⟨(R Z799 u8 8),Z2379,Z3764,(R (R Z7109 u71 71) u99 99)⟩,⟨(R Z1249 u84 84),(R u37 Z2712 37),Z5736,(R Z7361 u128 128)⟩,⟨(R u27 Z1560 27),(R (R Z3076 u44 44) u52 52),Z6470,Z7646⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R Z7803 u104 104),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u108 Z2155 108),Z3510,(R Z6984 u104 104)⟩,⟨(R u27 Z941 27),Z2437,Z3862,(R Z7131 u71 71)⟩,⟨(R u27 Z1364 27),(R (R Z2779 u38 38) u56 56),Z6056,Z7424⟩,⟨Z1629,Z3161,(R Z6532 u128 128),Z7675⟩⟩,⟨⟨⟨(R u74 Z702 74),Z7846,(R u74 Z702 74),(R u74 Z702 74)⟩,(R u108 (R (R Z2273 u76 76) u100 100) 108),Z3620,(R Z7006 u99 99)⟩,⟨(R u85 Z1123 85),Z2488,(R (R Z5019 u76 76) u100 100),(R Z7164 u71 71)⟩,⟨Z1447,Z2858,(R Z6110 u71 71),(R Z7445 u104 104)⟩,⟨Z1732,(R Z3210 u128 128),(R Z6620 u104 104),(R Z7702 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),(R Z7709 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1760 u66 66) u97 97) u100 100),Z3251,Z6702⟩,⟨(R u74 Z708 74),(R u37 Z2281 37),Z3642,(R Z7013 u104 104)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z2541,Z5100,(R Z7298 u99 99)⟩,⟨Z1483,(R u57 Z2929 57),(R Z6130 u71 71),(R Z7455 u99 99)⟩⟩,⟨⟨⟨(R u72 (R u68 Z390 68) 72),(R Z7739 u99 99),(R u72 (R u68 Z390 68) 72),(R u72 (R u68 Z390 68) 72)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3322,Z6922⟩,⟨Z747,Z2339,Z3735,(R Z7070 u71 71)⟩,⟨(R u85 Z1178 85),(R u116 Z2621 116),Z5429,(R Z7345 u104 104)⟩,⟨Z1523,(R u121 Z2982 121),Z6312,Z7486⟩⟩,⟨⟨⟨(R (R (R Z587 u4 4) u10 10) u44 44),(R (R Z7771 u99 99) u104 104),(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z587 u4 4) u10 10) u44 44)⟩,(R u121 Z2096 121),Z3433,Z6971⟩,⟨(R u72 Z812 72),Z2401,Z3816,(R (R Z7117 u71 71) u128 128)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u101 Z2738 101),(R Z5833 u56 56),(R Z7371 u104 104)⟩,⟨(R u91 Z1585 91),(R u57 Z3117 57),Z6496,(R (R Z7652 u99 99) u104 104)⟩⟩,⟨⟨⟨Z679,(R Z7810 u104 104),Z679,Z679⟩,Z2160,Z3551,(R Z6991 u128 128)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z2445,Z3879,(R (R Z7139 u71 71) u99 99)⟩,⟨(R u91 Z1389 91),Z2803,(R Z6069 u104 104),Z7432⟩,⟨Z1644,Z3178,Z6560,(R Z7686 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z247,Z7720,Z247,Z247⟩,(R (R Z1787 u3 3) u39 39),Z3263,(R Z6890 u71 71)⟩,⟨(R u74 Z714 74),Z2299,Z3668,Z7025⟩,⟨(R u82 Z1132 82),(R u116 (R u82 Z2571 82) 116),Z5141,Z7305⟩,⟨(R u85 Z1493 85),(R u121 Z2936 121),(R (R Z6140 u71 71) u104 104),(R (R Z7460 u99 99) u128 128)⟩⟩,⟨⟨⟨(R (R u72 (R Z403 u71 71) 72) u104 104),(R Z7745 u104 104),(R (R u72 (R Z403 u71 71) 72) u104 104),(R (R u72 (R Z403 u71 71) 72) u104 104)⟩,(R u101 Z1939 101),Z3373,Z6929⟩,⟨Z766,(R Z2351 u38 38),Z3749,(R (R Z7074 u71 71) u104 104)⟩,⟨Z1206,(R u116 (R (R Z2697 u84 84) u100 100) 116),Z5457,Z7351⟩,⟨Z1532,(R u57 (R u27 Z3014 27) 57),Z6338,Z7637⟩⟩,⟨⟨⟨Z618,(R Z7785 u99 99),Z618,Z618⟩,Z2134,Z3446,Z6976⟩,⟨(R Z826 u76 76),Z2425,Z3824,(R Z7122 u71 71)⟩,⟨(R u82 Z1344 82),(R u101 (R u85 Z2746 85) 101),Z5852,(R (R Z7376 u104 104) u128 128)⟩,⟨(R u91 Z1596 91),(R u121 Z3132 121),(R Z6502 u104 104),(R Z7658 u99 99)⟩⟩,⟨⟨⟨Z686,(R (R Z7817 u104 104) u128 128),Z686,Z686⟩,(R Z2193 u44 44),Z3596,Z6996⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z2455,Z3890,(R (R Z7146 u71 71) u104 104)⟩,⟨(R u27 Z1399 27),Z2824,Z6080,(R Z7436 u104 104)⟩,⟨(R Z1655 u128 128),Z3203,(R Z6592 u99 99),Z7692⟩⟩⟩,⟨⟨⟨⟨(R Z272 u38 38),Z7725,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u37 Z1885 37),Z3270,(R Z6895 u71 71)⟩,⟨Z721,(R u101 Z2311 101),Z3691,Z7034⟩,⟨(R u82 Z1140 82),(R u116 (R u82 Z2580 82) 116),Z5211,(R Z7334 u99 99)⟩,⟨Z1503,(R u57 Z2949 57),(R Z6160 u71 71),(R Z7466 u104 104)⟩⟩,⟨⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),Z7757,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76)⟩,(R u101 Z1998 101),Z3380,Z6935⟩,⟨Z781,Z2376,Z3755,(R (R Z7081 u71 71) u128 128)⟩,⟨(R u72 Z1237 72),(R u37 Z2703 37),Z5601,Z7356⟩,⟨Z1547,(R u121 (R u91 Z3040 91) 121),(R Z6458 u99 99),(R Z7642 u128 128)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R Z7794 u99 99),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u74 Z2150 74),Z3470,(R Z6981 u128 128)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u84 84),Z2432,Z3841,(R (R Z7127 u71 71) u128 128)⟩,⟨(R u82 Z1351 82),(R (R Z2776 u38 38) u56 56),Z6037,Z7389⟩,⟨Z1621,(R u121 Z3150 121),Z6524,(R Z7664 u104 104)⟩⟩,⟨⟨⟨Z699,Z7840,Z699,Z699⟩,(R u108 Z2261 108),Z3613,(R (R Z7001 u99 99) u104 104)⟩,⟨Z1111,(R u108 Z2468 108),(R Z4715 u56 56),(R (R (R Z7151 u71 71) u104 104) u128 128)⟩,⟨(R u27 Z1404 27),Z2853,Z6095,Z7442⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3207 u128 128),(R Z6608 u104 104),(R (R Z7697 u99 99) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7732 u128 128),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u101 Z1892 101),Z3283,(R (R Z6900 u71 71) u128 128)⟩,⟨Z728,(R u101 Z2320 101),Z3716,(R Z7057 u71 71)⟩,⟨Z1158,(R u82 Z2587 82),(R (R Z5353 u84 84) u100 100),Z7341⟩,⟨Z1511,(R u57 Z2955 57),(R Z6264 u104 104),Z7477⟩⟩,⟨⟨⟨(R u27 Z518 27),Z7766,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3386,Z6940⟩,⟨(R Z801 u8 8),Z2380,Z3789,(R (R Z7110 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u101 Z2729 101),(R Z5747 u56 56),(R Z7364 u99 99)⟩,⟨(R u27 Z1566 27),(R u116 (R u108 Z3092 108) 116),Z6474,Z7647⟩⟩,⟨⟨⟨Z671,(R Z7805 u104 104),Z671,Z671⟩,(R u108 (R u74 Z2156 74) 108),Z3512,Z6986⟩,⟨(R (R (R Z1012 u4 4) u18 18) u52 52),Z2438,Z3863,(R Z7132 u71 71)⟩,⟨(R u27 Z1365 27),Z2790,Z6057,(R Z7425 u99 99)⟩,⟨Z1631,Z3168,(R Z6538 u104 104),(R Z7677 u128 128)⟩⟩,⟨⟨(R u74 Z703 74),(R u108 (R (R Z2274 u76 76) u100 100) 108),Z3632,(R Z7007 u99 99)⟩,⟨(R u85 Z1124 85),(R u57 Z2490 57),(R (R Z5052 u56 56) u76 76),(R Z7170 u71 71)⟩,⟨(R Z1469 u21 21),(R u116 Z2886 116),(R Z6112 u71 71),Z7447⟩,⟨(R Z1733 u38 38),Z3211,(R Z6622 u104 104),(R Z7703 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15892 ok15892)
