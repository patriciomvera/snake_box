import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s25981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298275989428408090648) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 9445804899425009385484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 118211661586583) (lf 16846119099)) (node (node (lf 11342651529) (lf 9150449846254446313516) (lf 11342651529) (lf 11342651529)) (node (lf 1360147564766552102) (lf 120957017227296) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 122610177982622) (lf 3383707)) (node (node (lf 14429642887) (lf 12013633548) (lf 14429642887) (lf 14429642887)) (node (lf 12819341499) (lf 140753461313646) (lf 12819341499) (lf 12819341499)) (lf 1908841) (lf 3162443)) (node (node (lf 122606352326811) (lf 1062977067421630568) (lf 122606352326811) (lf 122606352326811)) (lf 1153027620231151800) (lf 2105577) (lf 107213927219244))) (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 129751902421006) (lf 15503581351) (lf 15503581351)) (lf 8120967193) (lf 141304224522429)) (node (node (lf 81605370723245044522893318) (lf 116561118134336) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1482805) (lf 8707908125872637149216) (lf 1482805) (lf 1482805)) (lf 15504023779) (lf 3260687)) (node (node (lf 120409073885339) (lf 1112479278651703328) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738221977629) (lf 9445795942803289505896) (lf 35738221977629) (lf 35738221977629)) (lf 136904835899561) (lf 3211615)) (node (node (lf 18144022470681) (lf 107761266884616) (lf 18144022470681) (lf 18144022470681)) (lf 125357547602052) (lf 2056371) (lf 16913031292))) (node (node (node (lf 13221601413) (lf 136350046027806) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 8560009910810986151962) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14698569883) (lf 141304358756543)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 122058407919676) (lf 2023609) (lf 2023609)) (lf 130307497681061) (lf 3457321)) (node (node (lf 51129505521677) (lf 13154803780) (lf 51129505521677) (lf 51129505521677)) (lf 139101174472885) (lf 68726792478765) (lf 3260783)) (node (node (lf 106113677910169) (lf 84671790792716) (lf 106113677910169) (lf 106113677910169)) (lf 1925315) (lf 16980549813) (lf 7084252369413516525592))) (node (node (node (lf 10134610055) (lf 1116985074618466344) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 8707854079378573721626) (lf 59926403915789) (lf 59926403915789)) (lf 138553297944788) (lf 14167680482238421467232)) (node (node (lf 954848893111255172) (lf 1026937269984690260) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120705081) (lf 130855172161606) (lf 8120705081) (lf 8120705081)) (lf 9003074085041038983332) (lf 3350935)) (node (node (lf 12684861581) (lf 16577790056) (lf 12684861581) (lf 12684861581)) (lf 12819325103) (lf 13503584176538450182222) (lf 13087473688)) (node (node (lf 55528357437477) (lf 107761535320076) (lf 55528357437477) (lf 55528357437477)) (lf 6241820741) (lf 1153058410315284712) (lf 837753100017549336)))) (node (node (node (node (lf 286727) (lf 711654509474201628) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 87970459942926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1108003719927611542) (lf 70926889492541)) (node (node (lf 221195) (lf 1116987273641721900) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 130852622024736) (lf 16040583343) (lf 16040583343)) (lf 6510338141) (lf 3260681)) (node (node (lf 2214797321) (lf 1071955127001006092) (lf 2214797321) (lf 2214797321)) (node (lf 138001394393243) (lf 8781541999571487998020) (lf 138001394393243) (lf 138001394393243)) (lf 66527500738601) (lf 3342667)) (node (node (lf 105014032031887) (lf 84671522357256) (lf 105014032031887) (lf 105014032031887)) (lf 565315) (lf 111830139851395718072385586) (lf 1116999922052169780))) (node (node (node (lf 1089541) (lf 1026906483659112476) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 8560136005003482988558) (lf 57728185999397) (lf 57728185999397)) (lf 1794139) (lf 139104127525053)) (node (node (lf 95668115988614) (lf 138551351017536) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447589) (lf 107763145932836) (lf 103916265447589) (lf 103916265447589)) (lf 15504007331) (lf 3195163)) (node (node (lf 981871590655615122) (lf 1112516662047604768) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810909) (lf 7449976939) (lf 3342687)) (node (node (lf 53328528793625) (lf 127552476479496) (lf 53328528793625) (lf 53328528793625)) (lf 12027664488512300269574) (lf 9224480056518695862450) (lf 1117009268907638868))) (node (node (node (lf 1105927) (lf 1116979577060327454) (lf 1105927) (lf 1105927)) (node (lf 15772115117) (lf 107762474844186) (lf 15772115117) (lf 15772115117)) (lf 68725987057755) (lf 9445881518900173848766)) (node (node (lf 14295441555) (lf 16912449632) (lf 14295441555) (lf 14295441555)) (node (lf 1564839) (lf 140750105870396) (lf 1564839) (lf 1564839)) (lf 134705812644037) (lf 3473717)) (node (node (lf 10805813403) (lf 16577511494) (lf 10805813403) (lf 10805813403)) (lf 9298023808193998979228) (lf 13429788191944845590572) (lf 3391859)) (node (node (lf 12953329821) (lf 6936696424625011425292) (lf 12953329821) (lf 12953329821)) (lf 7449731143) (lf 9298276040562678857908) (lf 711652310450946072))) (node (node (node (lf 13356032135) (lf 9372062974519473537064) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 8781713113267584204826) (lf 15906218149) (lf 15906218149)) (lf 138553297895580) (lf 17249067257)) (node (node (lf 954862087519273092) (lf 1135033558256894048) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622761) (lf 129757136912476) (lf 12416622761) (lf 12416622761)) (lf 61029808365639) (lf 3178821)) (node (node (lf 8117414157133615939724) (lf 15973376110) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 17114325167) (lf 17114718439) (lf 10469531676)) (node (node (lf 88255274414894044026257412) (lf 127552744914956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14295916741) (lf 1153058410315186360) (lf 117657945423896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084360458003596869660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 6936714440123032567822) (lf 6912598055) (lf 6912598055)) (lf 8120885333) (lf 114852675792889672658288700)) (node (node (lf 1206988891270258698) (lf 9298023803242437673012) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 434227) (lf 8781496943784004911136) (lf 434227) (lf 434227)) (lf 6510338081) (lf 3195149)) (node (node (lf 12416458905) (lf 891811142040076302) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 8781641079862801956934) (lf 1548349) (lf 1548349)) (lf 1621361843598295080) (lf 3277145)) (node (node (lf 122608365592719) (lf 7305631303900850290696) (lf 122608365592719) (lf 122608365592719)) (lf 1728707) (lf 2007251) (lf 1144021520219095098))) (node (node (node (lf 2483134469) (lf 9298275991627431346204) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826474012186542088) (lf 8560172033800502018062) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6376087579) (lf 9445872513899808129212)) (node (node (lf 1155209) (lf 1116998268757999680) (lf 1155209) (lf 1155209)) (node (lf 16443154597) (lf 127554355527716) (lf 16443154597) (lf 16443154597)) (lf 59930430971973) (lf 3178785)) (node (node (lf 1286173) (lf 12013830180) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 1941739) (lf 3178861)) (node (node (lf 53330676293661) (lf 8781496930589865377800) (lf 53330676293661) (lf 53330676293661)) (lf 117661100425350) (lf 8389566517) (lf 138551552344160))) (node (node (node (lf 4764803079) (lf 11275075624) (lf 4764803079) (lf 4764803079)) (node (lf 102266259734690) (lf 127553684439066) (lf 102266259734690) (lf 102266259734690)) (lf 12839492374438441861204) (lf 70927023841345)) (node (node (lf 12147990681) (lf 139653278580836) (lf 12147990681) (lf 12147990681)) (node (lf 2023591) (lf 127556503011396) (lf 2023591) (lf 2023591)) (lf 134706081079461) (lf 3408183)) (node (node (lf 12684861595) (lf 16577691740) (lf 12684861595) (lf 12684861595)) (lf 8523341883) (lf 139104127639781) (lf 3219847)) (node (node (lf 11208532131) (lf 8191075021639542636556) (lf 11208532131) (lf 11208532131)) (lf 7449731087) (lf 974935) (lf 774702705234247704))) (node (node (node (lf 1188963496369373188) (lf 9297969755648862617644) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103915460010125) (lf 7231862355198526914592) (lf 103915460010125) (lf 103915460010125)) (lf 69825498701855) (lf 141304224751809)) (node (node (lf 10268893331) (lf 12013600776) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 129757271130206) (lf 12953526425) (lf 12953526425)) (lf 128108608413863) (lf 3293509)) (node (node (lf 52229017165839) (lf 17181335680) (lf 52229017165839) (lf 52229017165839)) (lf 11806492703664705601592) (lf 1144045712696983726) (lf 1144021518205829148)) (node (node (lf 125906229436579) (lf 8560136003903971360780) (lf 125906229436579) (lf 125906229436579)) (lf 16443416773) (lf 17114833147) (lf 7896161310237346398232)))) (node (node (node (node (lf 1597573) (lf 10469769244) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 108861181181966) (lf 15503532199) (lf 15503532199)) (lf 8120885273) (lf 139105067180253)) (node (node (lf 1171471) (lf 963869282746941492) (lf 1171471) (lf 1171471)) (node (lf 1482931) (lf 8560280130087163756576) (lf 1482931) (lf 1482931)) (lf 70925010313249) (lf 3326221)) (node (node (lf 32437673631771) (lf 12013748250) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504365) (lf 8707908158857985982556) (lf 33539064504365) (lf 33539064504365)) (lf 15638257833) (lf 3277149)) (node (node (lf 8191210140627843104910) (lf 8707583853505326350344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1459212463387459588) (lf 2023635) (lf 14228676692))) (node (node (node (lf 11074084997) (lf 864777996316704798) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 8560289127390813863950) (lf 128105521160329) (lf 128105521160329)) (lf 14832853147) (lf 70927023726687)) (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (node (lf 1515699) (lf 8781650068370359042084) (lf 1515699) (lf 1515699)) (lf 130307766132963) (lf 3457315)) (node (node (lf 33537051025421) (lf 12617932860) (lf 33537051025421) (lf 33537051025421)) (lf 139100906021045) (lf 1925347) (lf 3309933)) (node (node (lf 10625756967207516225564) (lf 8781641045777941495816) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 876623) (lf 16712114389) (lf 1144050657881211000))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124066) (lf 8117414153830718210074) (lf 128655344124066) (lf 128655344124066)) (lf 12839492374438441811996) (lf 70926889590881)) (node (node (lf 14295670937) (lf 139654620758136) (lf 14295670937) (lf 14295670937)) (node (lf 3825639465) (lf 120959567364166) (lf 3825639465) (lf 3825639465)) (lf 9003074085041039229092) (lf 3359035)) (node (node (lf 121508719730843) (lf 16577708126) (lf 121508719730843) (lf 121508719730843)) (lf 12953575611) (lf 1135037413930598572) (lf 3383707)) (node (node (lf 1859747) (lf 90169349013516) (lf 1859747) (lf 1859747)) (lf 14430134419) (lf 2023639) (lf 810731502253277208))) (node (node (node (lf 1188972293469052932) (lf 9150422824656682041388) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 8707601881097975398432) (lf 1433647) (lf 1433647)) (lf 140202699612375) (lf 3162371)) (node (node (lf 10671546515) (lf 1112510063367127048) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 130857453863016) (lf 16711622809) (lf 16711622809)) (lf 9076870068535266394278) (lf 3227975)) (node (node (lf 86441664369572614550798358) (lf 1071977669606621276) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806492703664571351072) (lf 1958121) (lf 1144021518340046878)) (node (node (lf 125905424130181) (lf 8781641047976964751372) (lf 125905424130181) (lf 125905424130181)) (lf 6376054855) (lf 17114816747) (lf 9150548914451132366872))))) (node (node (node (node (node (lf 155653) (lf 9372062965723380514840) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 84671925010446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 122609976533143) (lf 9372081034554964132026)) (node (node (lf 756688309476966532) (lf 9298023798844391161900) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419407) (lf 122056528871456) (lf 11745419407) (lf 11745419407)) (lf 139652943790238) (lf 3178761)) (node (node (lf 7895918115861830975622) (lf 9396215820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 8191345264005464424508) (lf 105016045559963) (lf 105016045559963)) (lf 66527500755045) (lf 3195211)) (node (node (lf 122606352326807) (lf 76974940848136) (lf 122606352326807) (lf 122606352326807)) (lf 1153027620231151776) (lf 140753462198504) (lf 1144021519279570988))) (node (node (node (lf 1597587) (lf 954848889352650780) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 130851414065166) (lf 15503515783) (lf 15503515783)) (lf 1549291054145634328) (lf 139104664527069)) (node (node (lf 10671480967) (lf 117660629778496) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 8781713116566119088160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15772459235) (lf 3326223)) (node (node (lf 102815008776339) (lf 12013797408) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 16712016041) (lf 3244383)) (node (node (lf 35736342749213) (lf 108860778528776) (lf 35736342749213) (lf 35736342749213)) (lf 1026937276495052932) (lf 1859795) (lf 17047249022))) (node (node (node (lf 1351813) (lf 139648580960286) (lf 1351813) (lf 1351813)) (node (lf 1044936279962452104) (lf 8707583863400931000346) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16846119067) (lf 9445881521099734106334)) (node (node (lf 14161240211) (lf 15301640288) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 127555966140476) (lf 1564851) (lf 1564851)) (lf 125909316706469) (lf 3440943)) (node (node (lf 51131384602653) (lf 13154312260) (lf 51131384602653) (lf 51131384602653)) (lf 106115557073053) (lf 1639378441399517284) (lf 3285391)) (node (node (lf 12953329823) (lf 8559982881516640485388) (lf 12953329823) (lf 12953329823)) (lf 1925339) (lf 16443547861) (lf 702645111196188696))) (node (node (node (lf 11208351879) (lf 1134999473396383784) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 8781641055673546145818) (lf 59927477723149) (lf 59927477723149)) (lf 121510666338460) (lf 141304359002361)) (node (node (lf 954862087519273106) (lf 1117009263874277460) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825541145) (lf 140750776959046) (lf 3825541145) (lf 3825541145)) (lf 1892455) (lf 3375425)) (node (node (lf 14832345229) (lf 15839158380) (lf 14832345229) (lf 14832345229)) (lf 12819325087) (lf 13503516619794991923246) (lf 954870333587488792)) (node (node (lf 55528894308389) (lf 108861046964236) (lf 55528894308389) (lf 55528894308389)) (lf 12544308438262509879364) (lf 9445854497302812360888) (lf 9150422813661565763608)))) (node (node (node (node (lf 548871) (lf 92369446043676) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 7231844330904412749838) (lf 1368103) (lf 1368103)) (lf 1108007568553853078) (lf 70926889361469)) (node (node (lf 1155085) (lf 139649654702126) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 140748226822176) (lf 16040452239) (lf 16040452239)) (lf 70925010329693) (lf 3293449)) (node (node (lf 10805780631) (lf 1112519959240359948) (lf 10805780631) (lf 10805780631)) (node (lf 12819325083) (lf 8781641078763290329156) (lf 12819325083) (lf 12819325083)) (lf 1621361843598311524) (lf 3490133)) (node (node (lf 122606218076303) (lf 8781343808202534502408) (lf 122606218076303) (lf 122606218076303)) (lf 581699) (lf 2023669) (lf 1144021519816441908))) (node (node (node (lf 872488965) (lf 1116978477548699676) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 8707709957593427836942) (lf 57727112224777) (lf 57727112224777)) (lf 6376104027) (lf 9445872513900345131228)) (node (node (lf 1171597) (lf 139650862661696) (lf 1171597) (lf 1171597)) (node (lf 12685090997) (lf 108862657576996) (lf 12685090997) (lf 12685090997)) (lf 15772442787) (lf 3277083)) (node (node (lf 981886983952629915) (lf 1112518861070893088) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570745373) (lf 16040960235) (lf 3514795)) (node (node (lf 53330676293663) (lf 129751499767816) (lf 53330676293663) (lf 53330676293663)) (lf 12027736546106338197510) (lf 2007157) (lf 1144031966183538774))) (node (node (node (lf 1006706695) (lf 1144001175227203614) (lf 1006706695) (lf 1006706695)) (node (lf 15772016803) (lf 108861986488346) (lf 15772016803) (lf 15772016803)) (lf 68725718605853) (lf 2105473)) (node (node (lf 12147990675) (lf 17046683744) (lf 12147990675) (lf 12147990675)) (node (lf 1564823) (lf 108864805060676) (lf 1564823) (lf 1564823)) (lf 134705812644005) (lf 3506485)) (node (node (lf 103914654638235) (lf 14764703795) (lf 103914654638235) (lf 103914654638235)) (lf 4362592287) (lf 1639378441399468076) (lf 3252619)) (node (node (lf 12953329817) (lf 7231844329804901122060) (lf 12953329817) (lf 12953329817)) (lf 5302181903) (lf 991351) (lf 92369177608216))) (node (node (node (lf 7305658333200028598407) (lf 9372080988917983051816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992653) (lf 9445804907121590779930) (lf 12684992653) (lf 12684992653)) (lf 1826911) (lf 141304358969537)) (node (node (lf 2080579607) (lf 1135043453861691488) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 130856648556636) (lf 12416622745) (lf 12416622745)) (lf 108203214755541699262988326) (lf 3195205)) (node (node (lf 1302559) (lf 15972884590) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 16040911023) (lf 13087506460)) (node (node (lf 95119098552483) (lf 129751768203276) (lf 95119098552483) (lf 95119098552483)) (lf 134705007206597) (lf 8523849851) (lf 10201333784)))) (node (node (node (node (lf 1106053) (lf 7084387479601361141788) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 7305649321597894688782) (lf 11342766243) (lf 11342766243)) (lf 5839167513) (lf 114852675792889672121417788)) (node (node (lf 9887652997285959254020) (lf 125356405981236) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 483379) (lf 8560181050895361425440) (lf 483379) (lf 483379)) (lf 70925010329633) (lf 3244301)) (node (node (lf 12416393353) (lf 1112497969141694478) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 8781650087062056714310) (lf 35738222026805) (lf 35738222026805)) (lf 15638257893) (lf 3178845)) (node (node (lf 7010483411371519295630) (lf 8117288043145546956808) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1859779) (lf 2007219) (lf 13087801408))) (node (node (node (lf 4630618117) (lf 9372062967922403770396) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 9445615749340171108366) (lf 92919941079177) (lf 92919941079177)) (lf 14967087323) (lf 9335178535360133824700)) (node (node (lf 1319053) (lf 1135012667535917120) (lf 1319053) (lf 1319053)) (node (lf 9002857885867424759972) (lf 129753378816036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 59930430971941) (lf 3211553)) (node (node (lf 18143888236557) (lf 11006828580) (lf 18143888236557) (lf 18143888236557)) (lf 106115557187741) (lf 16040943843) (lf 3195245)) (node (node (lf 53330676293657) (lf 8117450172732132589576) (lf 53330676293657) (lf 53330676293657)) (lf 126457193447558) (lf 7852564533) (lf 139651063988320))) (node (node (node (lf 4764852231) (lf 125355600674856) (lf 4764852231) (lf 4764852231)) (node (lf 128654538801314) (lf 129752707727386) (lf 128654538801314) (lf 128654538801314)) (lf 12839366271999406669852) (lf 70927023808609)) (node (node (lf 14295474329) (lf 136354877866086) (lf 14295474329) (lf 14295474329)) (node (lf 2023575) (lf 129755526299716) (lf 2023575) (lf 2023575)) (lf 130307497435301) (lf 3424567)) (node (node (lf 14832345243) (lf 14898937907) (lf 14832345243) (lf 14832345243)) (lf 4228243487) (lf 139104127639725) (lf 3391869)) (node (node (lf 1351843) (lf 8560009903114404757516) (lf 1351843) (lf 1351843)) (lf 14430150867) (lf 2040055) (lf 9150359763266782461976))) (node (node (node (lf 1188972292462395396) (lf 7084387488397454164012) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884133) (lf 7305649331493499338784) (lf 130304812884133) (lf 130304812884133)) (lf 105785658228184424664186958) (lf 17249050817)) (node (node (lf 10671562903) (lf 16577003528) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 130856782774366) (lf 16711688377) (lf 16711688377)) (lf 131407143526599) (lf 3342661)) (node (node (lf 17044242358287) (lf 17180917879) (lf 17044242358287) (lf 17044242358287)) (lf 96718788228421268288241696) (lf 16040960233) (lf 13087522846)) (node (node (lf 99517413531813) (lf 8781496932788888633356) (lf 99517413531813) (lf 99517413531813)) (lf 1098999269653364932) (lf 16980599019) (lf 954846690329395224)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 120955809267726) (lf 11745419427) (lf 11745419427)) (lf 8120967253) (lf 139105067049149)) (node (node (lf 9961593097067773902854) (lf 1116991671688233012) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1532083) (lf 8707854082677108604960) (lf 1532083) (lf 1532083)) (lf 8657838113) (lf 3162383)) (node (node (lf 50029859676187) (lf 10335739930) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860085) (lf 8781713149551467921500) (lf 68723570860085) (lf 68723570860085)) (lf 136904835915945) (lf 3293533)) (node (node (lf 8191210140627843072142) (lf 90169080578056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1459221259480481796) (lf 2023603) (lf 14362894422))) (node (node (node (lf 13221568645) (lf 117658348077086) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 9445777878926756741134) (lf 828755251310133384) (lf 828755251310133384)) (lf 14967070931) (lf 115457138711704186634616894)) (node (node (lf 1237139) (lf 14362083414) (lf 1237139) (lf 1237139)) (node (lf 1564857) (lf 107764756545596) (lf 1564857) (lf 1564857)) (lf 128108474425541) (lf 3227941)) (node (node (lf 51129237069837) (lf 12617441340) (lf 51129237069837) (lf 51129237069837)) (lf 103916399599773) (lf 2056427) (lf 3342701)) (node (node (lf 10625756967207516209176) (lf 8707863076682223829000) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 876635) (lf 16712114357) (lf 1144052856904466556))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 8560136011600552755226) (lf 1417261) (lf 1417261)) (lf 139103053766869) (lf 70926889590849)) (node (node (lf 14295474309) (lf 139654889193596) (lf 14295474309) (lf 14295474309)) (node (lf 3825639449) (lf 122059079008326) (lf 3825639449) (lf 3825639449)) (lf 8707908163813707907236) (lf 3440955)) (node (node (lf 12684894365) (lf 15570108467) (lf 12684894365) (lf 12684894365)) (lf 12953575599) (lf 1957999) (lf 3408255)) (node (node (lf 1351717) (lf 8560027917512914272268) (lf 1351717) (lf 1351717)) (lf 14698569875) (lf 8658034793) (lf 9150395792063801491480))) (node (node (node (lf 11342520455) (lf 9297996777246626889772) (lf 11342520455) (lf 11342520455)) (node (lf 61026049777679) (lf 103364830920736) (lf 61026049777679) (lf 61026049777679)) (lf 122610245099679) (lf 3252619)) (node (node (lf 14429642899) (lf 1071955126732570632) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 140753058660456) (lf 1531963) (lf 1531963)) (lf 9076843046387410583718) (lf 3260743)) (node (node (lf 86441664369572064459407374) (lf 1112519964609069148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115691421857) (lf 2105583) (lf 11274838056)) (node (node (lf 99517413499013) (lf 8560289126291302236172) (lf 99517413499013) (lf 99517413499013)) (lf 5839052823) (lf 17114816731) (lf 1116976278525444120))))) (node (node (node (node (node (lf 548869) (lf 9372080980121890029592) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 7231817309306648477710) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1108007568553951430) (lf 2072701)) (node (node (lf 106507) (lf 954857685445673004) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 127554087092256) (lf 16040452263) (lf 16040452263)) (lf 139652943757470) (lf 3211529)) (node (node (lf 1253401) (lf 16577036300) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 8781641074365243818044) (lf 12685107355) (lf 12685107355)) (lf 57731273498665) (lf 3244363)) (node (node (lf 122608365609119) (lf 8781280757807751200776) (lf 122608365609119) (lf 122608365609119)) (lf 1153027620231119008) (lf 1007733) (lf 107214061436974))) (node (node (node (lf 1597603) (lf 963856088607408156) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 140747018862606) (lf 1384489) (lf 1384489)) (lf 12691900407449786155032) (lf 139104664527037)) (node (node (lf 11745222791) (lf 12885688384) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966136882) (lf 9445795903220870905888) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15369789603) (lf 3326231)) (node (node (lf 120409073901723) (lf 16577200160) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311917) (lf 1117020816129425576) (lf 3277151)) (node (node (lf 53328528793629) (lf 120955406614536) (lf 53328528793629) (lf 53328528793629)) (lf 1630279) (lf 1859763) (lf 963886881576763476))) (node (node (node (lf 1613957) (lf 954849988864278558) (lf 1613957) (lf 1613957)) (node (lf 12550774947) (lf 90170288537626) (lf 12550774947) (lf 12550774947)) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (node (lf 10537345171) (lf 15435874400) (lf 10537345171) (lf 10537345171)) (node (lf 1466535) (lf 129754989428796) (lf 1466535) (lf 1466535)) (lf 134706081112293) (lf 3375413)) (node (node (lf 51131384569869) (lf 16577495108) (lf 51131384569869) (lf 51131384569869)) (lf 139100905971885) (lf 1639370194860933164) (lf 3309935)) (node (node (lf 10805813401) (lf 8781343810401557757964) (lf 10805813401) (lf 10805813401)) (lf 15705260226) (lf 16443547829) (lf 7084261376612771282968))) (node (node (node (lf 13355835527) (lf 1144006672785342504) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 8781650062872800903194) (lf 12684992677) (lf 12684992677)) (lf 138553297944732) (lf 17249067261)) (node (node (lf 954862087250788484) (lf 1117010363385905238) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639513) (lf 122060555403356) (lf 8120639513) (lf 8120639513)) (lf 61029942616135) (lf 3408193)) (node (node (lf 14832607389) (lf 16577822828) (lf 14832607389) (lf 14832607389)) (lf 17114325179) (lf 16040943847) (lf 107212585041944)) (node (node (lf 55528894341157) (lf 120955675049996) (lf 55528894341157) (lf 55528894341157)) (lf 121510330785989) (lf 1153058410315284664) (lf 105563317338136)))) (node (node (node (node (lf 286739) (lf 7895981168451274506268) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 7305631307199385174030) (lf 3154452519) (lf 3154452519)) (lf 9076798001593970114710) (lf 68727329235005)) (node (node (lf 1206980094170578948) (lf 7084387492795500675124) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131404458745999) (lf 8117414157129253093408) (lf 131404458745999) (lf 131404458745999)) (lf 53332690051105) (lf 3326217)) (node (node (lf 10268893321) (lf 12013649934) (lf 10268893321) (lf 10268893321)) (node (lf 16845856923) (lf 8781650085962545086532) (lf 16845856923) (lf 16845856923)) (lf 1621353597059760168) (lf 3211609)) (node (node (lf 122608365592731) (lf 6051252706886319079432) (lf 122608365592731) (lf 122608365592731)) (lf 1614019) (lf 2056437) (lf 107214866743354))) (node (node (node (lf 2483101701) (lf 1134992876326617116) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 7305793436785970806798) (lf 57728185999369) (lf 57728185999369)) (lf 8255152219) (lf 9445872513900345131196)) (node (node (lf 1171593) (lf 954868680561950784) (lf 1171593) (lf 1171593)) (node (lf 12416622757) (lf 120957285662756) (lf 12416622757) (lf 12416622757)) (lf 8634112179769926238370) (lf 3490077)) (node (node (lf 981886983818403986) (lf 1153057305031344160) (lf 981886983818403986) (lf 981886983818403986)) (lf 95509714830349899919622172) (lf 15906726115) (lf 3359079)) (node (node (lf 35736342732825) (lf 130851011411976) (lf 35736342732825) (lf 35736342732825)) (lf 127008023044231) (lf 8121131061) (lf 126456924258400))) (node (node (node (lf 1543577607) (lf 9372062969021915398174) (lf 1543577607) (lf 1543577607)) (node (lf 15772115119) (lf 120956614574106) (lf 15772115119) (lf 15772115119)) (lf 68725987057749) (lf 70927023841401)) (node (node (lf 14295474323) (lf 126459138850916) (lf 14295474323) (lf 14295474323)) (node (lf 2023615) (lf 120959433146436) (lf 2023615) (lf 2023615)) (lf 128108474179749) (lf 3522869)) (node (node (lf 121506840682651) (lf 14765416540) (lf 121506840682651) (lf 121506840682651)) (lf 8523358271) (lf 15906726117) (lf 3449251)) (node (node (lf 864779649745649816) (lf 7305631306099873546252) (lf 864779649745649816) (lf 864779649745649816)) (lf 7449862223) (lf 1040503) (lf 6862963498122637312024))) (node (node (node (lf 1122313) (lf 6862999537914772619308) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 90170691190816) (lf 15906349229) (lf 15906349229)) (lf 69825498701911) (lf 17249067201)) (node (node (lf 5838725143) (lf 1144050653250650208) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 140752253354076) (lf 16711622837) (lf 16711622837)) (lf 128108608643271) (lf 3227973)) (node (node (lf 18144022454287) (lf 16577839214) (lf 18144022454287) (lf 18144022454287)) (lf 1581121) (lf 17114718383) (lf 107212853477404)) (node (node (lf 125905424130211) (lf 130851279847436) (lf 125905424130211) (lf 125905424130211)) (lf 14832804037) (lf 8389615675) (lf 136349643374616)))) (node (node (node (node (lf 1204357) (lf 864776896805077020) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 103363622961166) (lf 11745435815) (lf 11745435815)) (lf 8120967255) (lf 114852675792886373586534460)) (node (node (lf 11611119757) (lf 139650057355316) (lf 11611119757) (lf 11611119757)) (node (lf 417827) (lf 8707755003485306273824) (lf 417827) (lf 417827)) (lf 8657838173) (lf 3260685)) (node (node (lf 828750302635278472) (lf 990890333842407438) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026797) (lf 8781713137456840015942) (lf 35738222026797) (lf 35738222026797)) (lf 128108608659625) (lf 3195229)) (node (node (lf 8191075032088930599054) (lf 8191075019440519381000) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1613893) (lf 2056439) (lf 107215269396544))) (node (node (node (lf 4630814725) (lf 9372080982320913285148) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 8117459183229922230286) (lf 101716168319113) (lf 101716168319113)) (lf 14832853203) (lf 9445872510601273245884)) (node (node (lf 1319049) (lf 1144019866924875840) (lf 1319049) (lf 1319049)) (node (lf 516153) (lf 130852890460196) (lf 516153) (lf 516153)) (lf 57731139018789) (lf 3277089)) (node (node (lf 33537319477275) (lf 16577232932) (lf 33537319477275) (lf 33537319477275)) (lf 139101174472891) (lf 16846282987) (lf 3244397)) (node (node (lf 10625612834976808796184) (lf 8781532959386884407304) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1035945575395639430) (lf 16980582645) (lf 1144039662764933220))) (node (node (node (lf 4764917767) (lf 126455112319016) (lf 4764917767) (lf 4764917767)) (node (lf 128655344124076) (lf 130852219371546) (lf 128655344124076) (lf 128655344124076)) (lf 12839492374438441861148) (lf 70927023808577)) (node (node (lf 12147957893) (lf 139653412798566) (lf 12147957893) (lf 12147957893)) (node (lf 9076653869361316282518) (lf 130855037943876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134705543946405) (lf 3473719)) (node (node (lf 103914386186381) (lf 14899634270) (lf 103914386186381) (lf 103914386186381)) (lf 8523341871) (lf 16980484325) (lf 3416479)) (node (node (lf 15235063971) (lf 8707583855704349605900) (lf 15235063971) (lf 15235063971)) (lf 14698586323) (lf 2089207) (lf 783709904489005080))) (node (node (node (lf 9740061028098481635332) (lf 7822257251347178405932) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 8117306070738196004896) (lf 130304812884109) (lf 130304812884109)) (lf 105784551419033653416149022) (lf 17249018049)) (node (node (lf 10268893319) (lf 882803942382665736) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 140752387571806) (lf 12416524441) (lf 12416524441)) (lf 131407143297191) (lf 3162439)) (node (node (lf 34636696870927) (lf 17181892736) (lf 34636696870927) (lf 34636696870927)) (lf 11806492703664705601568) (lf 1958125) (lf 107212987695134)) (node (node (lf 95119098552453) (lf 8781532961585907662860) (lf 95119098552453) (lf 95119098552453)) (lf 1761367) (lf 16980599003) (lf 9150539907251877609496)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 122055320911886) (lf 15503515811) (lf 15503515811)) (lf 6510256153) (lf 141304224719069)) (node (node (lf 9961593105863866925062) (lf 9298023806540972556346) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466531) (lf 8781641058972081029152) (lf 1466531) (lf 1466531)) (lf 6913040483) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 16577151002) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860077) (lf 8781713150650979549278) (lf 68723570860077) (lf 68723570860077)) (lf 16712016101) (lf 3342685)) (node (node (lf 8191210140077751713934) (lf 8191093033839028895752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11953940565910645915652) (lf 2056419) (lf 1597536))) (node (node (node (lf 1155205) (lf 10603986974) (lf 1155205) (lf 1155205)) (node (lf 1044936279962468516) (lf 87971265249306) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 16846151899) (lf 141304358985951)) (node (node (lf 1269907) (lf 126458199326806) (lf 1269907) (lf 1269907)) (node (lf 1515687) (lf 108864268189756) (lf 1515687) (lf 1515687)) (lf 128108474425509) (lf 3309861)) (node (node (lf 51131384569883) (lf 16577429564) (lf 51131384569883) (lf 51131384569883)) (lf 139100906021037) (lf 1941613) (lf 3211631)) (node (node (lf 106113677910173) (lf 8781650052977196253192) (lf 106113677910173) (lf 106113677910173)) (lf 12175328519692063621130) (lf 16980549861) (lf 5829873772398985314328))) (node (node (node (lf 11208302727) (lf 954855486422417448) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 8707709964190497603610) (lf 33538124849165) (lf 33538124849165)) (lf 121510733455517) (lf 70926889394241)) (node (node (lf 14295670941) (lf 963886874932985940) (lf 14295670941) (lf 14295670941)) (node (lf 4362543145) (lf 127556637229126) (lf 4362543145) (lf 4362543145)) (lf 9003056068993060733092) (lf 3506491)) (node (node (lf 14832378013) (lf 15570722920) (lf 14832378013) (lf 14832378013)) (lf 12953575583) (lf 61030076833839) (lf 3539327)) (node (node (lf 24741763391523) (lf 8707601870102859120652) (lf 24741763391523) (lf 24741763391523)) (lf 8043744303020015894674) (lf 141303956283577) (lf 7822257240352062128152))) (node (node (node (lf 92919001325703) (lf 7822284272944942678060) (lf 92919001325703) (lf 92919001325703)) (node (lf 61027123585039) (lf 107762877497376) (lf 61027123585039) (lf 61027123585039)) (lf 140202699612319) (lf 3318163)) (node (node (lf 10671546503) (lf 1112519958971924488) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751533025091634) (lf 130857722298476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 9076870068535266164902) (lf 3293511)) (node (node (lf 88521357615255) (lf 1071978769118249054) (lf 88521357615255) (lf 88521357615255)) (lf 141300197728417) (lf 1941737) (lf 13087604776)) (node (node (lf 125906229436549) (lf 8781650055176219508748) (lf 125906229436549) (lf 125906229436549)) (lf 122609976631495) (lf 17114816699) (lf 1134990677303361560))))) (node (node (node (node (node (lf 155655) (lf 7084261378811794538524) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 6051252710184853962766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1108007568553951382) (lf 70926889492573)) (node (node (lf 122891) (lf 9150539918246993887276) (lf 122891) (lf 122891)) (node (lf 12819226767) (lf 129753110380576) (lf 12819226767) (lf 12819226767)) (lf 1144036915530088606) (lf 3227913)) (node (node (lf 1677910025) (lf 1044933529236733964) (lf 1677910025) (lf 1677910025)) (node (lf 16845873339) (lf 8707863105269526151228) (lf 16845873339) (lf 16845873339)) (lf 66527500754985) (lf 3260747)) (node (node (lf 87421577519247) (lf 78074452492296) (lf 87421577519247) (lf 87421577519247)) (lf 1153027620096901280) (lf 1007699) (lf 13087703092))) (node (node (node (lf 873787397950718084) (lf 9298122869240100470812) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833158153) (lf 7231970431693979353102) (lf 31338833158153) (lf 31338833158153)) (lf 1549304248956256280) (lf 139104664395965)) (node (node (lf 11745353871) (lf 136352327729216) (lf 11745353871) (lf 11745353871)) (node (lf 11363716797751741530148) (lf 103365099356196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 15772475619) (lf 3162395)) (node (node (lf 837756402579759250) (lf 1044933530578911264) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810925) (lf 1925227) (lf 3318163)) (node (node (lf 35736342749209) (lf 122054918258696) (lf 35736342749209) (lf 35736342749209)) (lf 12027736550504854511682) (lf 1728691) (lf 116561319559252))) (node (node (node (lf 13221798021) (lf 963857188119035934) (lf 13221798021) (lf 13221798021)) (node (lf 15772000419) (lf 103364428267546) (lf 15772000419) (lf 15772000419)) (lf 1810525) (lf 9445881521099733975230)) (node (node (lf 12147957907) (lf 16643981408) (lf 12147957907) (lf 12147957907)) (node (lf 1466519) (lf 130854501072956) (lf 1466519) (lf 1466519)) (lf 130307766132933) (lf 3391797)) (node (node (lf 10478164998020239958042) (lf 13289021510) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 139100905906333) (lf 1639378441399517228) (lf 3482023)) (node (node (lf 106113677893785) (lf 87970325725196) (lf 106113677893785) (lf 106113677893785)) (lf 6375989319) (lf 16443416757) (lf 86871619387416))) (node (node (node (lf 13355901063) (lf 9298275998224501112872) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 8707908122574102265882) (lf 11611185293) (lf 11611185293)) (lf 1135028616763703452) (lf 141304359002305)) (node (node (lf 954862087519223940) (lf 1144031961552781398) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953526453) (lf 127558113624156) (lf 12953526453) (lf 12953526453)) (lf 57731273252903) (lf 3522881)) (node (node (lf 121508719730829) (lf 15972810803) (lf 121508719730829) (lf 121508719730829)) (lf 12819226783) (lf 17114718443) (lf 1116999920173121560)) (node (node (lf 88255274378863047984037892) (lf 122055186694156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14832804051) (lf 1121531563521933496) (lf 864774697781821464)))) (node (node (node (node (lf 548883) (lf 9150359765465805717532) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 90169483231246) (lf 6912548903) (lf 6912548903)) (lf 6510272597) (lf 68726792364093)) (node (node (lf 1206988890263601156) (lf 9297996781644673400884) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176664227982) (lf 8560136014899087638560) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8657838175) (lf 3178765)) (node (node (lf 10805780617) (lf 16577052686) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150620029082) (lf 9445804930211334963268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1621361843598311464) (lf 3227993)) (node (node (lf 122606218043535) (lf 87970057289736) (lf 122606218043535) (lf 122606218043535)) (lf 1630403) (lf 2007267) (lf 1116999922454822970))) (node (node (node (lf 4630585349) (lf 1144000075715575836) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 8191237152325639897102) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 6241869851) (lf 9445872513900345000124)) (node (node (lf 1319055) (lf 963875879816708160) (lf 1319055) (lf 1319055)) (node (lf 12685058213) (lf 122056797306916) (lf 12685058213) (lf 12685058213)) (lf 1876069) (lf 3490079)) (node (node (lf 981886983952621714) (lf 11006271524) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187765) (lf 16846266603) (lf 3309929)) (node (node (lf 53328528777241) (lf 140746616209416) (lf 53328528777241) (lf 53328528777241)) (lf 126458200121538) (lf 8389566549) (lf 136352529055840))) (node (node (node (lf 2617319431) (lf 94569274638376) (lf 2617319431) (lf 2617319431)) (node (lf 15772115107) (lf 122056126218266) (lf 15772115107) (lf 15772115107)) (lf 68725987057693) (lf 70927023841377)) (node (node (lf 10537345157) (lf 136354743648356) (lf 10537345157) (lf 10537345157)) (node (lf 1368215) (lf 122058944790596) (lf 1368215) (lf 1368215)) (lf 134706081079493) (lf 3359031)) (node (node (lf 10537361549) (lf 14764925020) (lf 10537361549) (lf 10537361549)) (lf 4228341791) (lf 16980484331) (lf 3187075)) (node (node (lf 10699552943005363372067) (lf 8117288045344570212364) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 6375989263) (lf 974951) (lf 7822194189957278826520))) (node (node (node (lf 9740061028098481635332) (lf 7084360466799689891884) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906218125) (lf 6936714450018637217824) (lf 15906218125) (lf 15906218125)) (lf 53332690001951) (lf 17249050873)) (node (node (lf 84023517438318590189256710) (lf 1144052852273938528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526441) (lf 127558247841886) (lf 12953526441) (lf 12953526441)) (lf 131407277777095) (lf 3260741)) (node (node (lf 52229017165851) (lf 17180917811) (lf 52229017165851) (lf 52229017165851)) (lf 70922862567457) (lf 140203773485231) (lf 1116999920441557020)) (node (node (lf 99517413499043) (lf 140746884644876) (lf 99517413499043) (lf 99517413499043)) (lf 16443482325) (lf 8523833403) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 9298023790048298139676) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 107761669537806) (lf 11342766215) (lf 11342766215)) (lf 6510272537) (lf 141304224768221)) (node (node (lf 94568470126724) (lf 954862083492184116) (lf 94568470126724) (lf 94568470126724)) (node (lf 417811) (lf 8191345248612301635616) (lf 417811) (lf 417811)) (lf 6510321697) (lf 3293453)) (node (node (lf 17044376608787) (lf 1112510063769780238) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723839311931) (lf 8781650099156684619868) (lf 68723839311931) (lf 68723839311931)) (lf 16712016103) (lf 3244381)) (node (node (lf 8191210140627843104918) (lf 8560009900915381501960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1459221260487139394) (lf 2023651) (lf 1116999922857476160))) (node (node (node (lf 1122437) (lf 105563719991326) (lf 1122437) (lf 1122437)) (node (lf 128104447385737) (lf 8191246159524894654478) (lf 128104447385737) (lf 128104447385737)) (lf 16846135515) (lf 2089087)) (node (node (lf 87970460827784) (lf 136353669906516) (lf 87970460827784) (lf 87970460827784)) (node (lf 93696104730989123072213014) (lf 140748495257636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 59930162274341) (lf 3326241)) (node (node (lf 51129505521691) (lf 12616958003) (lf 51129505521691) (lf 51129505521691)) (lf 103916399665309) (lf 1958123) (lf 3260781)) (node (node (lf 10625756950164884652056) (lf 8781541966586139164680) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 745551) (lf 16712114405) (lf 1135043458626453624))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (node (lf 128655344107682) (lf 140747824168986) (lf 128655344107682) (lf 128655344107682)) (lf 12839492372788973043740) (lf 70927023611969)) (node (node (lf 14295441541) (lf 138555109113976) (lf 14295441541) (lf 14295441541)) (node (lf 4362543157) (lf 140750642741316) (lf 4362543157) (lf 4362543157)) (lf 9003074085041039229124) (lf 3506487)) (node (node (lf 121506572230797) (lf 14899142750) (lf 121506572230797) (lf 121506572230797)) (lf 8523341855) (lf 15906676909) (lf 3539325)) (node (node (lf 1368227) (lf 9445453618654073847820) (lf 1368227) (lf 1368227)) (lf 14698602707) (lf 2023655) (lf 9150368770466037219352))) (node (node (node (lf 1188972293469052934) (lf 837764095133827116) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877763625100) (lf 8191093047033168429088) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 105785658228184424664121374) (lf 1157564759124410560)) (node (node (lf 14429659287) (lf 1112496869227397128) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 129757942218856) (lf 16711622825) (lf 16711622825)) (lf 9076870068535266394310) (lf 3211591)) (node (node (lf 52228882915343) (lf 1112519963132674118) (lf 52228882915343) (lf 52228882915343)) (lf 11806492703664705568800) (lf 17248936169) (lf 1116999920575774750)) (node (node (lf 125905692598437) (lf 8781541968785162420236) (lf 125905692598437) (lf 125905692598437)) (lf 5839151175) (lf 16980598971) (lf 963853889584152600)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 127552879132686) (lf 11745419399) (lf 11745419399)) (lf 8120868889) (lf 141304224653533)) (node (node (lf 9961593105864873598986) (lf 139650460008506) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466515) (lf 8560289137286418513952) (lf 1466515) (lf 1466515)) (lf 7181459491) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 806234503990509600) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977645) (lf 9445804944504986124382) (lf 35738221977645) (lf 35738221977645)) (lf 15638241449) (lf 3162463)) (node (node (lf 1318945) (lf 103363220307976) (lf 1318945) (lf 1318945)) (lf 116561454579844) (lf 2056403) (lf 16644595832))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 6936696432321592819738) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14967070875) (lf 141304358887647)) (node (node (lf 1728659) (lf 136353804124246) (lf 1728659) (lf 1728659)) (node (lf 1515671) (lf 120958896275516) (lf 1515671) (lf 1515671)) (lf 130307497681093) (lf 3375401)) (node (node (lf 33537319477261) (lf 13153894451) (lf 33537319477261) (lf 33537319477261)) (lf 106115557138605) (lf 59930565189677) (lf 3244399)) (node (node (lf 10805829785) (lf 78074720927756) (lf 10805829785) (lf 10805829785)) (lf 1794243) (lf 16980549845) (lf 6346382606463792283672))) (node (node (node (lf 13355786375) (lf 1026913080728879144) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 8781532969282489057306) (lf 59927477723173) (lf 59927477723173)) (lf 139103053717661) (lf 70926620958785)) (node (node (lf 810733705035399300) (lf 9150548947436481200212) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362543129) (lf 129755660517446) (lf 4362543129) (lf 4362543129)) (lf 9003074083391570215076) (lf 3309885)) (node (node (lf 121508719763613) (lf 15570231400) (lf 121508719763613) (lf 121508719763613)) (lf 17114341567) (lf 69826438324271) (lf 3277185)) (node (node (lf 29140078370853) (lf 103363488743436) (lf 29140078370853) (lf 29140078370853)) (lf 1744981) (lf 141303956185273) (lf 7896044216647034552344))) (node (node (node (lf 11342520453) (lf 864785692898099244) (lf 11342520453) (lf 11342520453)) (node (lf 1360121175480778766) (lf 108862389141536) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 139652943790294) (lf 3547567)) (node (node (lf 14429708439) (lf 9395658764) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 140753327095916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076870067985174806694) (lf 3342663)) (node (node (lf 105014166282395) (lf 1112519964743286878) (lf 105014166282395) (lf 105014166282395)) (lf 869299194305118368) (lf 2105581) (lf 13087637548)) (node (node (lf 6641602578041397330052) (lf 8707908114877520871436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 122609976631447) (lf 16846250171) (lf 1143997876692320280))))))
set_option maxRecDepth 524288 in
private def p25981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31de1ef84628e4b1d0c3924245804209140964c7585aa044415680de98731bac3424691811e1a443a88c388747011c1f584d507452fee21b8bfa8ddb1bb43a5869f0e0a026c08d83bc98e700e45e34c71894a009a3a2c3f9077a0ea438187510ded19ee3938744899312ec26485a880bb00cc13084b70cf5016e02d805d05a91afe5e0807105c61afa637c4e50a150a06361828098db104c038468d8dc21a32635c5db118d31a60a6863498cf16f43164c658c1e1152631c051178130d60848497037508260288c448403082400b820097f710d42d44a8d97721522354c7510d511ad661a86b494b314e45fd439f871a0e7a51fca3f0266050452c4a3f951a04ec51f4c618d0a317e3a8869098bb0e3402383a098b710e405e85f7025907e614d81f88e331c643a186ee98b310cc231486b8bf6191a433c60f0a8d218e43388630ca621aa62bc28705a930e634280708bef119423185f70b7e30e262ac43917c50c3e14d8363061d314e14580a898a3126422a4c4f85360c3a626c28b0a6e094a204c5d90811312e2d48c0d07260f12150c2a101c931263488751188f1a14622c10900e1310e29d85a89883099c61fc1d304ad30f615681fe8e930f4c2d445898e92162261dc01b025d3026145853718111abe39586ae98730f9c61bcc130b5130d63a18688986700cc258867a98630e341d14c2f892e114a616c49b037130ae0848076985305bc613c491184b04240db407983162f4a03bc079000201da611c3e117193086165837e98330e3460c8460983f0fac1f28c0c983b0fb460dc38d008a0e8a60cc3eb07ca303a60bc47f0bb203fc2044c1583a60812609c3930a720f12358c53b0a7216a2353c6a70e9e1ac2605c4331815304621984648d6f1b8435b4c0f981a0f125c5c5d91715303629a85330b51302e0b184649813096400e80a8980f0ab416a4c0582c62faa601c39f07420fa41f884c30b52300621e853507892ffe0ae846297fb008c1e2412b887e04aa5fdc1d904b12fae01f8bea97f30e4c2d44bf58a6e2fd25fbc02101bd2fd61338b7497e7074c0ff4ba787de2e9a5f8c48b08a92fbe00a812c97670e345d94bed807e074c5f046998dc21a625f5c267012d2fa63a186b4977f14dc12c8bbf04a91c563a8871497cf14dc12c802507892f965a4845497c714dc1e24be184ce07fa5efc43309052f76145853716e92f6e2df862c97b3050c22a4bd7817a18d25eac53704b12f4e05e8bd1887e04a25e7c02b011d2f362ec85d5090d2f2e2ec85d508fd2f260c8836901512f1e0e98026978b0b142d284f8978708d4041472f8e5e0e6a5e0c02b00e51aae3a186aa977f074c13b4bbd976a023a5ddc60f04c605142a386bb01212ee639c871a976f0a7c14e8026976b1aec2a342398472044c0414bb3808a0fb41cf4bb18d76151239cc7270e712ebe17a8114975b0f0c2404bab8ace0f125d4c0fb080d1b3e2ea83650d9d191e2ea8646974f17dc316469b8d361d3c3414ba5938e04ec54047098e120ef2343c74b0d0d1cce3a88732966b174c59a4ba385f22cd25d0c35f0cda0e125cfc14114990bfe149811905fd2e7614982fe83270afc15d8192973710c40bb811c97330b2c1c24b9783920e0a5cacb87011d2e4e34e86eb8ea21baa5c8c6f50e612e3e593868e971b0e245c4c033171202325c5c3d308112e261cc8b878d321b8437947598df21d2c34f46d98eb21b625c2c5d30a42178a2aac5bd0aaa18aa597c35d07091b361af83808d7f08bc15b8b2f0d7d19fe33f86cc854b0a4415246c18baa17c432141998e8e1b020cac195059606625c1c1b717031a443a886b296ff167431546e78cfe1b9a5bec5d30b760bb42f146c78eaa1b1a367c5fd0c8d1a0634086cf056d1cb63ac872c96f717c42d442b385320aca17ec29305f92de62f8864496ef14c45bac1d304a51f3e3e9841b0f9d18d621c81288c6318d42c6863096e7176407b83d3080d1fd62e985b70fe91fde2df863289c30adc59786e289b7174c3fb44a98bae087425484f8870f136c2c784e087070e1c15d838296e305745b7c3ed08c52db60c08b6b817a04a25b4c5c309ad2d9e17a8240830b04540c282d496cb2d3c258872f8de2143433ec67d0e5d2d8e5a68b61969e2d7e39a8b5d8e961bb2386c6eb0ea21c325adc04107412d6615b86c30e9a1b4a1d9c38f076517a62e982f70bd1090e12182cb0c912d5e2c6859f07e51fe607b811484871754203859f0c8508fe11f82bd04851fd617b85e68fe71fcc3fa87f9081e1fea5aac2f90bd11fde17c85e68fe71fc43fb84110fe51fc620a841b0fe12d4e11084a109f12d462db85e0969f0e24258802f073519ee04786930cf61bb41cd4b4d896215125a5c69516931d0c38c4b47871212dc01a839a968b0f542d44b43805a08ac0394b418a620f1259fc0250a560f1235ec7270d792cf621d85a886070c0c0bf8126967710fc1e241e78062079c0474b39849e0f12047c085011d2cde0288072966b16d42f2409d810e0272599c2f107091bd63a786f496630adc3628b2f8eb21b3a596c05301392cae3478b298e9e1a6a593c74f0d4d1aee39c87270d2d079e0f386930e961aea2d7c44d0b5e1842067c0c5019e009a592c5d704320b520fcc3650bfa0c3a0f6c1ed03f2009a591c21909f107d607b840683d70f040f581f5004d) (q (ReplayFast.packedGroup 6 0x1c22623c02f188d33be29b8cee9b4700240394da199da11d26cfc3e11b1136760168c8e9b37009c06582069b3300bc1f08c2f0e320e626b8c43d1ae1365e21e843b1af1365601a84b70739364e02983cb0135364637c86d49b1f2d246174d8d8d46349a697c1091a5d362e23a83f5076136261cc87191991361e303849908b1361636b87129b07119423185bf0be616a21b2c5fd06ca19126c0c16b171935fe1b1812c9afb1c0c37d44e189c20dc26bdc443088235e625f84cf0b5135de5a483bc9aeb33246938d738d461c726b8c53b078935be20783a89adb05b45c64d2f809634ba6b5c4cd040935a62178c2f87c230ba6b3c03707da307407080e70b8a044c1594d6587f211d26b1c6990125358607f840a8e1b0e6438684229abf10bc6a0848d164e32326aec4331681356e1e686d08e4704cc218816f08ea1c8439186a90df2047400383a89ab3340c0494d5782821c9a6aac3e719fd338e0e98ce298af0a0c62b4d53882606da6a8c18f03220b526a7c3d9081133262468cc89a9b054c6a5c0bd025935266a28208991f082402883c7191d351e21984609a8b1a1462f8be09a8702fc1fe83dc83e307c40134d4182de10c408e4d3f89520ed2031c06100c60b5269ec0470886110463e8c3098670f246194d3b99fe0f12353c42f02da047435381b69a73012c6244d3787d231f2355c42f02da1aac08e472787161c9a59dcc0d167534d663082089a670e3c5a04d3182d6026a697c1710922349c696c1b717d21a82695c6831652349a694c06905a9349e1e781710135349602983cb02da04cc691c09b16560232690c22b166d347e0848b889a3b00cc2588d1b9a06023268cc5371675345e1298257042a0d841474d1589161142689c03d012d344613780969a1f07642564cd98b763362686c4c71789341e1fc8d069a170fe4684c4e511791c9e1f087268b8f037c2e380e09a0f0f2427283a69a0b023c681cb870735340634e8c5f011d33fe297852d0b5133f606f80e10b8e0aca67dc6f90e2d33e621c8b4099ef19f42884cf58d321c22679cbfb0b5214bc1e24cf185962de2677c28b04b133b6369872099d70e341e24cb7879232da674c443061a04b2673c3cf0fe1339602283a099af0f3c66b4cd985da1792631c0bf07b903a62698c5c81c73364631401581d200540714ce384d2080a670c4370872313a61cc02b045632fc61c8bc099bf11042d44cdd98c2023a66dc043040600840704c91808a324266ccc61179d32f634e869f18be1bac3438cbd179d335e0bb809a99ab134c60e4cd38d3a317c0484cd1809601ca667c4a109f133361e98406999730e41cc4cc98856114a649c42b1925331e34c808c998b0ea4661ccc1073132de25a8cb699831bd43744cbf896a0e6a65ec03318c632ee0f0839a997312bc1cd4cb78736139437486f5075532d61b08c4e996711d4658c7250df5143e26785590b7e30c2285c50f03c2142a657c6f718be0232656c6f50d0532ae0178ca996ba321a653c5450e6a2d741cd4ca58c7e11fa651c601061d328616a8c9f81f203f607e8026993b2ca404d46ab8d561a8404d4c9b8b46137a64cc4ef075d325e1cf8c958b861362649c48908a532461ef8c30991f0fe434186f5075132363898452991705245b54c898066321e1f08398990b07440134c8387d216a2640c3bb08a931fe00b825298fb130c26a85a898eb010c63a4c73964e10bc639811c98f70f7c2294c73801e1b42619c4e50755308e2b18bf78cf61bf25f0c02b01192e6e0198398971b012c04d41118216044416a4b89809601c23f8c04b01391d7e03280a88eab10d421b84c30b511d4e029875187f20ea2370c1770dc21d3e003809a8e9b2fdc5ea474b89de0eca3a3c05307511d0e02f838f18e51afe01586be8bef0a6c2fb472f807e2f82395c3890e5d061607981848e4f02145c4471f810a308a388c38918651c3e0428b8c80bb0e2402e4239806e08e2370c0891735090e2ea82428c7710843f844eb8b9e13aa1ccc38907310e761c4839c872f0e241cb439b87120e6a2e6c5cd0c75047e044811e874f0e2c1d343ab87160eaa08ec0890239027e043809e85470a4415142a785220a9a050c0870141026e043809a87530e2c1d4408d810a0232048c0850121024e04280928d4b1d3435240ef8dc203ba351c6e10d451b4e3a886d28e171cac38546ad8e561ab20e7c747039d16263aa85888e0f1d543a946df8e4e1b7a382c7430ebd1c0e3a187108e031d2c38746f98e961be2368c74f0da100463a780108daf1d3c38f43bd8e0e0ef236ac70507791b4e38183bc8da31c041de42b78dae0ada35cc6d5056d1a9636982b68cf31b4415b41cf8d72073a077c6a501dd004633c8010965b0f2c0438b2c978b00ec1d04ba38ba62e8a5d4c3d917512de62ea8b78970b0bdc5c24b558ba62d525a8c5d316a12d4e2eb8b52875f0e3c1d746438baa190a322c5d50c890f761c883dc8bcf174c2f345e38ba6178a2f0c5d30bc119262ea86488bcb174c2f244fb8bae13ea27fc5d709fd13de2eb84f69647175c59144f98bae13e227ec5d709f90ed61c783b487630e3c1d844ad872612b21d0c38d074107d62ec81f4880b1764202440d8bb21032203c5d9080d102e2ec840a87470e341d14b778b362f123fac26916ed148629087f496b70e345ad4c798852) (ReplayFast.packedGroup 6 0x1ba366cb5d0da919ae179866b0d993b1e1e18dec9d8b16e426d4ec384420a3a743ce8708e93b0635187289d7f0d0c1c14d658856359275ec14101210aa601c82a9046a07fa0b3c1671d4d3aee12d8bdc9d2718841be815f1d253ae60b284649d6f189c2d44eb5855e0802759c2d518ae0c041284eb1860a049a6f6c1511bd939560268e549d5f01940134ead88ca118c1e286270c360f9c5fc4e35879e38d2753c03f1d4d3aae0b38ea9807a09ac04b4ea784e2025a752c68718553a8e29b8570978700e45e14ea180a630ca74fc1d31d3b0f040134e9b86c60b526decdbd00e13a660b5810503993a5e05e8c8b088218d474ac5c707e60382749c2af06913a4632b88a69d1f12544634e8d803a12a41d94d21805a3482627c3c90755308e1e48c23075513de27b84fd0b3a296460982c9087e313a745c05f07653a2625084f69d0f1ca4351809a9d0b32b403a4e839cd60c1405e83c302592cde0288b37195a30ca08ec007023905f6060817d02513a0615781fe9cff09945ba4e7d80ca1d2a73dc15100f139e60ad837d069139de11981d103fd39d609d811c9ce72d2c0484e7189a213042d444eb8c1e14a45da449d841e12742754e6f82e221ba736c06509e60eca735c30504a91d1e1e587469cd318a40af855908ca13442608bfa9ccf09a461f4d8d8ea6014c6c686fe9ccb01441fc8cb30751398e2178137023938560a1848d085631926c5c42b0dae2ca42468d2702e201246c547478dea2ca4029874701360fd470a4c39809630e2730c1d3060a095a72fc3c30a9e119a1d5c051075539766b885a89cb731143428c5f0dd602341cc8c77826231da72cc02b1a9305046a4471987321c642284e5782823662729c0ff080d392e2898b529c271154663ccc70e3936ce70980929a5304ec38f4b07971e023252ec4331b6528ae7098090915f019c6944825904a2b12456c6e10d1d22860c5812e913703cc2404899914e2284422c41b1149208e72585bf0b82057400a81bf0b2216d431386231c6e208c0578463145610cc21c81f5160e297424781771089225e09c86e09047392c2df85c102ba005408581cb0c4638dc411848f02ba118c2198af0908f0104618482398b217042df85b50b22101c41188470642226c44b84111131211e45888ad082222ba422c845109210444234e4b8c4638dc7298e4a9cab013c3404e5389362a1a728c3c90751392e313861d0c46392c71b48898042005c07248859112107c4424e4f83a6081a725cac5104a392a726c02f1a3d392e1c188a4904b0dbc54348238b7e16d42c8882b104607d420888249c9308bc153cdd3054d391e1c783c49c8b04cc6f74e4380ca0ec2720c0f7081138fe16582bb02291a4602586909c7b010c0728021040938ee01d8c309c730f2c3a34e378c46187457f4e3582ee2e32719c25d0125228e0b2801491070dac324487b85920e122e5c3b308110b962e582e501d61a92064c0d70192009a439cc7d10e3011c618486f809636f4039486d93fe27aa189c86d110621c4189887a90db21b4439831b10dd21b618b832310d91a46015869081eb22944538415114503c607a80f1004d38c601780709c5f00cc0474289850a0a2416a4e2d8c4211a2715c15d08d11b865938b29079e1b82714c4b107352e4e5c98b4e9a3700cc68d4e2781f6009a712c29d03b22fea711c1d300720812710c3c30bae17542b848e391c6277a70fc26304c22a9a4ffcac504ba2aca4edc9db096e27fa45fc36706c62f5245dc5b90bcd1fa63f488bb0fd610543f648bb8832105c46347e991761fa421088be9c3b00cc5ca83989c37014c02589a29c330f0c04b801704ad239609c809091c7097c4ec48df80ce0eca46ec04301bd1fce05d80de8c771fcc31d88dd082e104c47148dd91be1074472463b883e18ec20c88dc9c2f016c0414c9d809632743474e1582d612026c7cd8f0d2932a665486929c272d2c2294e1180a60eaa707c0331b8538365a484589c1718e423b4bb5976a024a704c43f03021202703c26f1c0b14c412b4e038e32115a391c3c707f21c8a700c3e11bff0e6438c84529bfb00ac02587f101362f04038835301d6083435f42ab82260aac06f4dfb825a37e601082569bef15043684df587c211426f9c051075137c609d8def806602326f6c0bd060a04b26f5c1ff040614745be4de98c92190c15d858d0bc917d62b5822109f117ce2f985f50789379e009801d040d379602f874a9b5f00c42598dae919f0d6462748cd8cca0da42b68b7886e719441a683728ad315a4324485597561912281c8cd10ae21542818852919b233c28485071199233e4698505119d378e00983b297e310ac5f84de1810e05dc2188da50135377e21983c49bbb00c46edc261011d36d61c58db49bb31394286c50d1baf19f437e4dd5975a11fc1b586449ba706643644d7f9afe2daa6e8c4330901373e0a6843908c537361e184629b9700f40b1809699070fc46414dc9887e371e0a78b6a9b8b00ac6e1c1410119370634382089b7f10a42314dbd993a1a0a6ddc3df1b7304ec217845296db05245b64d77992610ac6bb4db782da026a6dacc330a5236426d9c61f08c136c60158daf8a8a1aec0474dad885e1b4a6d5c4a107652f0e0898bc2981f0e3c60744f189e20b526d4c43f0335321e0178c869b4f1bac1cc4da58d46))) (q (q (ReplayFast.packedGroup 6 0xef61de8b4908ad3f6e2cf862a9fb30ce412b4fd789da343a7becf7d07353f5630284649fa714a42a14dbd809636f27cac2af1f293f46010801701cd3f3e342869d1bf93f367de869c9f2b3e54740474788661d1a654cca901253f2e37b8eec9c9f12dc727417f887205f40ae80430872322c05e817e825706040a5830502550d4e1e8804b0d1e1a4c5948687013602741a980708897021437886e90de61ce436886990a92112c0494fc98dee1d4a7e3cf37025d3f16257839c9f871a7c37c87529f8300cc1f08145170d13ae0a284ea9f7f04ec6a244cb899617041004da787c2387235fc3df1b4d0d4e075835304f61afa7cecf9d0dd13ef662f86eb18ed31463038c509f7700cc230846507be04c45c34fb9887205642324f5d855e3d721d4c0510751310e12c8a5918853ede02e899a98db37cc0288c6c9f6b12447ba4d53881e354a7d9c133036d3bf62468efc9f4b3e942034e2d82ca38b25a6c529169938a60198e289f630df40a581cc9f5f006c00980e4960f04cc5838faa89fb088427e4fad887204ba7d5c1331a812f765ee899a9f5304cc68e4e039c062d1a7d3c3e11c06321a7a5c3cd1e953e961e980e09f470fd40b58f1a9b0b361423b4fa18c1e04f422a4f9f84b6151a789c14b1e252d7e1cd8b5f0a913e7637a8eec9f3714a46ad4f998c0a11a27cbc6a91a813e5601088dc9f2714a41e486d09f2314a41e486d29b3304dc2178d989f1f08947b6464986be19220c4c0430311383670686ee9f1b343c2d44f8b82c6118a7c4c6f30d1a30aa3fccba901ce038417587f8895b07542564f8784b6372a7c2c5290a8d3e0e0738021040d352e0a78d4a9d8f3b1c7304ea38baa175c1458ea29f0310ac7844f7181123e02089c1131ee13e062188ced1c313dfe0018b271cc53df637887390a953dee14c829d04093de60018e62846b00dc08680bb01c108ce11a823305a93dde0a8812c9eeb0fe470c4f7381e60b527b8c2ad11b93db60e98f6c9edf1bd46194123804e02ec62b40f981f2048a7b6c2651d013dae0b284629ed309945ee4f1783a62dd40ff82030a723c5a727c529194d08e611c84f1076530f601c82351879301e1328e4e851b0a343af418982a62f5c05e80e7030e06246034f67885e04dc2294f65802e2f527b0c1d31ec13d8e1388e809ec30c1413282509ebf1ce42a44e1982de10c423a4bef84d60c140aa8e1917de025a7aec0bd02a223726d0c42b091a36827a5c0891e953b8e21f8ee29eb7132c2d44f599b060f127abc35d06fd048e1b18123032d3d563138bfa9a9b10e46a64f53893207f61b781b883e307f40f84f5185320a741034e5f885e04ec22a4b038bae176403283b4953b397c2ac4a3f826204fc51f807916052a46548814515393d3e1e983f2970f024c5c383989e9b05046644df3879237ca7a5c4310da13d26218816f023d3d1e14f829b02593d1607c80f311b93d0e2198eb89e83074c65a4f3f8d2a2d247814f3d89ca313a79dc4391bd93ce605e815100860abc0734f378886337a65ac257196a094a79ac18b17ad37e62988df89c9f010c1578e4e990b010c103417f82fe31d66428c74884f176c2134c2389ca308a159c5c505653cce2c6859d09b93cc62ec80ff05a93cbe0a08d1a880303ec2004edd87923b7274bc1491d2d13ae13184ea9bc30f3c6f046ab826e1aaa353c1370d4d31ce0448c72971f04ec5c74e65878e39926c6c3cb1b1939be1e78e6e9b5f09846d74cb7806a32da6afc1371abd3cb60178c44977702145dd475387961d4a472c26311c90aae01b82aa997f00d465f4f2b805a32fa0e7c295039d39de01c8e76993b0d3464e4e118796384224ec505093939861328e609ccf14c47334f2980820e7a687c5391a1d3c9e07b8b8a975317645d44b858b6e2e12792c0f303353c8e1c78d5c9e4310e40a684649e3f18142334f1d8c52156278dc42b08e93c660a08d8f9b1e383a6fcc3051bf2049a088c04302213a560b58f12880303dc2008e949e2f171426b4f15876200dc1c780bd087218d4096802701fe0d8c746821d04720b5228ac4a10a2a2c8a789c0bd1d613a060218e8082230abc642811111b931de5cd8c771bdd3c4613c8b749e1f010404b4bd782a62f5a718c0511c613c3621c815908cd0c0e0a583029e1712d468d4f0989220fe41e384749e0f0be42f243a998da0ea2782c3cf04f21fc2781c3e119253c0637486f316521a346fe40c7818e009a655ccab0d25301e6428c069dff012c6934efd8856115277dc3c517f30e445fc4ea59d4a1a4a77cc6f30d1a0822695c04b1a56311277bc5b90bc13bd61c68be29de712bc6724ef1899a3172777c38b08560f1c3684b6d887e2db2776c0510ea13bae26383a09dd314c41294d8b879e362a773c3df1dad3b9601d839e994704946514e8782e20f3c246842b1d0d3b8e05e812e9dc30f3c04d4edf87be2e6a76ec08700a636d276dc3d30809356e2158d5a9db314a42a24da38d261a1c6d14ed7808a0e7a76ac0bd024d32161c7806919091d461e387508adf15bc1e24ed38bda1842768c5b3054908be106822e9d9f16c41524ecd8a4617a2338c67105e62cd2765c5b50bc139d62f68b9c993b19442e6c5eb0b992f8664e8be09bb700cc6ed8b871b292e3e2178e75171e02426a2c02b009635140394ec985da16ec159406f8d0e) (ReplayFast.packedGroup 6 0x3ab2088c15b022117de21985f69cd309cc7344d9b8086366a6c1c3c31b05424e2fc83c48d1719f43454e5d9cba0eba6d1cda303cd424624b8a2a9eff05b424b83e1085e30bc6ff8f7f0e25332e6658d1e840b02f46bf820497032e046f74c33805a30ca847cd391b893e4e1f484c89cbb128472e4ee388722dc25bacc0d16e913160b58dc688df11bc560400b879e021c59486d10016349a11cc05f047112e61c58f92800304ec1e8816d18e61a3c6e1800100061aaa24fc18d06163b8a0eec4b90989073e0ee849f039d34de69b839e997700bc3438b5d19763342846c5a309b1422e0208eeaa113004c666839ea10f10a4515505784c214a482b4e4b96a23bdc60d46358ad6392a061c439018618d409640c38182006c0618407076118d6060838f08720f1484386350766129c23183d31b0518d600d80650c69421e0608e430762006c31acff70c69030603380c1076203fc31a4ccd875e237c6665085871e17cc2c0857d0c5930fe1328c3ea107098c57f5081828a38ca5fbcea117ee158e27285290792158a654c033195141fe5248acf02ee285a462c4151189387e2b6836986d2191226fc5bd16fe137a4ffce1f13fd406e83e8ad291670d8412b48a78c9a194c4594845908a229a2d3c2c70b4e101a4eec0332035276e4ee89daa037406c049507d84c22aa24eec4b1096a277283dc69316ba322283cc06d016d3f3e7de8fcea0ef10e40a98462a0bf3d340a08d750e3a0004786c6991b853c261358f0e8613110c1844d67978a017c6d5905e99631d446588f08867300ec05e815307da359c19c8f0c908f12bc42341bb86de06ea83ac4f3192941ce01d8bc5073e170c832507182d63722837c43f1c8d41b62198b709a2700f4688427584ea344a71dcdcb02c638ea835c0330712021421786d10d1e4152834c01300d2333c1d050678a62419629c84d8a0c7062c2415061990e3ff6017804b1ffa1bca2f7cc1f0bdd31ee34a8045169231ec1cf505f978a32547724eb9886618a475c4fb99b2e33aa71dcfb908c905560aa8ea6996705b46c94c8181221a5c34a873916922f1e640854888ab183c13180910d2e1a5439c8b4908aa409c1dd83df1c76152219cc165017a0ce46a6412383a6048a5abc3cf07f232cc71c45998a3a2d42102c0bd0226166482f8b570072016c5e380d9021a0b5411981d1040a009c2e18bf8978f02f42cc905f16ae171c5fc8bc68b33162c2cc505f8b4e164c1f9505d89a62f1282dc043055e081a82ccd791789415e3038bbc8bdf0e346ef42fd8bde0bf282ac13b0119414e025816d0d56000c6de4ee180963b82828c5b90bc9413e03283b2a09b0a7414c80430409412e11588f09d5f0a7414f838f1d5d05360a68d40a04b0b141619024a09312d44984e559caa1b8a823c29b1ccd411614e829909a60812812c531051e3f9a409c29d053633ba408c29b0532204c4084fad84b638127bbc26d1c0b0a7414d8e048fcf0ae41638299053e3dda3e0c267034b0b14161829d0536094412b8537051d06860d281a9034220520d2c7e7034a1f02703c29d0536381a7a3c29b053e3eb26d4c2c3058e0a6c14f81271b523d1a6b5c27917a9312614e82991ad5205e5838133000e312202cc0592049204e40b831b10253b4e2d88ed29eef045406f4d4188723d1a175c0e105d6039a262c4c519e5003e0998b271e96003c6a04309817a0c247bb50278286409a821c2631f093dbe25384f891133f945a680011ede1cc237ec8890df9410605f80e69673009459c501ba0361a4a81fc43f0316120281ecd7118f940ee2988ceaa0730bec097503787920fe47768639206b1bec39284729df33be4643503383163b8a816c02d205940c605e8f76a05f10bc09b8c509b6b01441e48db4a05b08ac59b4d639ac61cea815c38b085640a66c88eec99bb00b466e4e85969e330479e4c4f8c0e3f4a286c50d189d30ce028822b1d0a30ca5c8cc3317221512813c60f08b132366398c8c99bb08241308cdca04b0e3401d8bb6a04704e4719c0311c65408663987129c7712bc71d501f8b3e18b280ec0f708151cfe39e873f0dd61be41cd80011865406e5ae839c93e327c409a89d294c305045304fdd8266298a67ec0f319f93ee630c86230aa63bea54ec03318be1bac046839b073204c454e4a3f828228fa444c67b0ac1171626e85c50b86222275bc6211f71186e30d8eb68b2f174c2eb858b0b2e3f7263fc53118fd3e0e15780431f0540662e183f30b461372616c36f1859405e1cc901587be401a0bfc15d02fd404e6d4812ca0231d1c34786e918ed398e1e88dbc8e9f05b43a78e629f070e6c1cc84af07be3e0a807c05f07612a7625783df15394036061812ca01704ec3705009806e08d4073829f05a9401e2198bfe97e3182c5f848e787f2123c31c88e6a00b182c22c40178042005c06f5003879e36f2530c13314c140060a0871e94872a6c09d8a4286730ce40734fff887e37b27fec68d188916662cc83f29c170f4421881771c153fee3148a9c9ff305c46c94ff786c6066a7fac15116d53fce14c829d03fd3fc61ef8d469fdf1a1c7964fed8d1a2e227f5c4390bed3126624808c99732d7465c4fe99bda0f0c7354fe785360a7412c4fe58a5212c46534f858c123e127cecf9d190d3f8e25b8b5e9fc30f3c3684fdf8c0e3e127eec4df0a49)) (q (ReplayFast.packedGroup 6 0x3f457a80b5135e2bec022897112ea02bc1cf83a1144a0fa41f885831a8a303c115843d18fa2ada15bc52b19d505ee57d81b913de03f457a897112ea05ec57f82b705fb01141c68bc5073e170c6cb83e91a750ade4f781b915da26bc6e286930d0e30ac11580e9156d05ee57d8aed01fa25cc4b782fd135e371434a8b4917d21a4c343802b0282125c0848d1f188a30ac61a81b7009e0134116834b0d020adc37186af06e205ec3078e5e85fb14f45768141008a0e3417e8ab704c2125c1cf907307be421c1e242fd95da0504022838d01fa2bd44b88975092e02b45e2839f144a170c26183e90b52115421e8ac9078a0c24293853514ae000458041b981fa2bd4088c433183a0fb41c68f6b1a8e33ac2de85f30aa218b207ec0fd15da10ac0888a8b03722b5c1f082fd135e04240178e57190e27bc37980ab0d1a2e2451242fd815a02c4512905f13dd06e607e811115160bf45718aed008a0e7c1ef81b914ae1adc64986a10e2626bc6c58e5c8d6f03f45768141028633744f746a1808a0e7c1ef8111151603f45768c931a5e1c745128699015637144f741b981fa0444022839f07be2a2c5768d5f026e001c6498d750e3a289435b80ad185226ba088c0fd15da12240dc8aff05fa2b8c21580b5016626bc4f7802b02222b5c022839f07be1a8452b813b19261c74394c69920a91a8602283a102922bfc57686a1159218c40a2860f103d1a861f883e905fa2b8c235897112ea0c242d484a11999044605a89af016627bc015897112ea0f846ff813b028a295c56480bd0606044402e8ab686a302bc54541b98372289405689af01fa2bb421580af151602ac4f78dc50d2a2d247a683df1cae3b5c56b41b98afa0bf457180fd15da0e3c4b88975079e06e44d7803700be02d41d88a8b07ea12340b88f1b0e421ca462f86a90d461d3c52b80bd004e3a3459f8443088202c482c89ef1c1e2b5a0dcc3cf01fa2bb4215835113de02cc545848d02e22e3434e86a10e2a1aa45f487251fde295c09b81b91df93fbe0598a8b029e09d456481431a5d33ce05e8c55860604421a8c04b0afa2bec17e8ae301fa2bb44b8897518aa2a2c6798b291c6a3b8452b816b1916110c22083510d262d747348c8715ad39a60228d7907410d460a4802b011a05141a84cf3805625c44ba868f0d0641540468a57028a02f4564830302222d0c55b4c559b161a3c6e24477808a3baa1a8cdf9159103f61a88afb0afa2bfc1a88afb01fa2a2c0ae8975016a2ecc4d78ad70af202bc1c48b01144a14a40258de114ae3fac6a6435181fa2a2c05a8bb3135e2b5c1a88aff169e1ba40578b29144a11dc770435181fa2a2c17e8ae3016a26bc5d98ad706a227bc015838f12e225d462a83df07ce0fbc5cd8cf319fe1bcc2ce83c50d3210e422d8a571fde2b247348ab718723fde0578a249fdf25c44ba81392046024c55b825b1ce2156262ac53d01fa2a2c17e8ae3016a26bc5d98ad706a227bc015815d071e25c44ba8dcf1c56118c52b8e370c5217cc1e18bfb1592223409c80930d262d7465f8ab703aa09a465a435181fa0d4223bc16b02ee11da07ec0fd16020bf4571838f1fde315452b4fef97662b5c7f789af005e05bc08484911e9227bc055900314493fbe17e8ae317662b5c0cf846b00be02b41d883f5092203047f78a5681832f5c6a6815301823fda7f7c0ad144a0f3c70c872118be02c472289ee9a2304cc85140fd833e2ecc56b83891fde27bc01e8163015602c451289af1a22012c77f86a301f93fbe4ba897108d60bf4571819f0186295c5d98ad702663fbc4d780ad144a428e370868f1c893fbe4ba897108d60bf4571819f0186295c5d98ad7006639145838693000e3fba061c15301853d260b785ff82662e0c72240fd95fe14a4512808705fa2b8c1e6838f08d61c246f0842914ae35fc5b583c5017a35340cd824f01f90bf617e89ef01662a2c05580b1144a26bc77f869f0df23bb223bcbd714ad0d460598a8a85fb0bf45458317135e363472e43178056323a17ec2fd07f20c5c56b8bb315da12241e386fb0e4a3c6c0b586f70e2a3b5c1ef8c930276051452b8f1315910c5e04283c7071600cc18b8aed02ba0d4437b8c5f0dd63ef40478b9b073610a421c83df0da611a429f90a311190d4677687531cba26ba18bcc890dd21bd417ec0af0bfd06e60b78f4908ee06dc0dc8351062e0b7c1b886e30db20bf2851c62915fd42866c58712a10714e430d4edf80e23ef43424ec99dbe373a72ec0ad144933765f78ac8991b09844ee488f976a2bfa446cac904b609748418ab70c3218562988f408bff1d4c512448788861104264406f80a204241c6897112ea00b42438429087e10f452b84c9026e2bec229822b00de1c5a243c97112ea0f142938cff181a128c57f8b010b5233741e485f90bfe27bc2438d4b02d6295c21781371919184e1c6897112ea39722c2cd7109910de666886850dd63caa1bac14f17d50c7e30985850c290ba614c82e905a907ce0f98ec8856b0de415a8374863b0c9c18e888c862b0c54192831f111d427e15e82cf02294276058909b93fe277a84cc3df08a1425e01d909580be020a822c4b71561229e32a88a69da70c6c7694df984da37e26bfc0bd1afd31260238c489e2b011c82242fd86a20bf26a1c43b1a85353e07d8d4e9a83350478a4ead82ca) (ReplayFast.packedGroup 6 0x1ba437786f316521b445a4868d013602742288b8902d609e42a081051d2e31fc5624117820e277c0619001157d041e4cf8117020e2aea08bcb5b1e52170c05980ab14f6285408b83d107962b1c55e857b02362b242f08ac303c3126c63541179e520fa40618abf016629ec4cf80ab022e2af40848a150236414c5238b5b1e52170c49e8939039e0fd45808ac120de0dd422a9064839f0ebc1d884a1044616a466784430a6a391a08dc99f016629ec0558a1500962d6c79483df01862afc49e893907d2132408d8ac1160235d41fa8131026e0ec4523801b19d1046e1c68d70822f02ac50a80b314f6267c0618abf021236348298ac1148e10fc1ba8aa7005a13146de410781862afc05980ab14f6418450a40c38186277c05980b114f6267c5d985ff1575030e0618bb3022d030e0618bb31575030e4cf808b020e030c53d4107815e041a08bcabb016a02b453d8a15022e2b0408d8d8d1579046e53d8a15022e2b045128ac514ae1a3c5454117806624f449c843315ae2af41c78e8b1c8e017c1d884a707fa360c0988def0d262d746ae8d7107362b142d484af096e12c45538ac3046e0ac4711410793be00bc0838afb167e291a083c9df005e023c12d8def026228540838ac1022e1a0c3748b8919a20e641cd8105044a0f7c25781e1156d045e5948e3515c63b82083cdef005e023c1c48a15009624ec49b843315ae31dc7de8edf157a1ba45ae86850d3a0e3c66882e3020e2db4523811707a22f8c5634117810e026c04e811702ea046c10680110daa073c35c4b3f942a1a3c3498b2916ba38d480b8ac095f71a4c5ae8ec915f52c060258e8695ff00bc6474afb990e2afa576c171200523360198d011a4d17fe06189df072a2bec560802f015634ac50a40c3833e00bc49e893901162bb455e8aff1586400455f858102122b2424d8b011c860fd438683df0186291c7a485ff158205ac6a3875f119a2f7a061cf3501852c060cf907895ff2bb455e802f127a24e48008abf15fe1a4c3438b5d188a347c5cd8b4f1e56001c50a83df158a2a9c0c48a47160e2b046a3843303712bfe8008abf127a37bc7228131148e35342fb8afe95db00bc18b820915821a145768c5f1b8a2afa57fc19f158224f449c8317157a40040618abe95f72aec5768abd005e10cc7238527127a24e471d81631b962b14231846504b60fbc302908516be12c45614aed95da2aec2198afb13be0fb47c54afb95da2aec219802b04121a1462f808d02622dba576c051086600bc5768051015628547968af58e8e1a0a576ce5b13bd2b8e0b58bd7148d2b5e2199010956f336c5534a57964e2ca40b88d271b26001c55e8fab071e33e45234a2580660e245608a25157e295c56184b11a062b045128abf016a29ec0568a8b818239145234a57816a29ec560805f07620fd449e89391bca16045638ac9079a14a42498f710186291a512c0b514f600cc0a08d9e935f02c44ef42138426009a4bac5f90c8525ce0b28ffa8d030f7c3404971896e32324b7c033028a3562447c215051d22365ac827e903f00cc6b18b4c84ab14c412a46e38c0232d235bcaad15ce08ac4d246b58ea633045a346a7892210c40b783c71eea32c439080071f2d168e2d1859d08891a8638a8733178d188e5a386190dde0eec5f24619806a3f8a309c3c7205516162d1858f07e50eb65d48027075a0404205427582c209d22a7c26f1b9511561c68d971a7501be0bd806f016226ba037c17b01662a2c084845515da125c0558a2500de2adc1ba8a5701fb04dc353816d000606dc35a8d1e80df05ec0558a2501662a2c0168d1f0d121c0c2a78ad702f602cc545810908aa2bb424b80fd15ea3ca45ad83df07d20fc421183f500de184c571454f88aa2bb40bd80b3151602c405589af20c2289222ac17b01662a2c07e8af502c610cc08880ab01622b5c2318a25135e0f7c0178cca86a30584784417b88aa05ec05689ae837318642a786231df505ee0bd8ad70b0a06e457680fd15ea115421989ef00663ef43428ae304120d422c2c1b915da03f457a84551e6a295c21989ef02f62b5c019838f015e0f14545852702661c3c1ef8d471ed6350c302888d177a25c44ba8aff1c6e33fa22ac1b915da03f457a843313de05ec56b8033144a11545458585135e012c72d458588aa2a2c0dc8aed01fa2bd421989ef02f62b5c019858507be351c83b8f6b08c6181452b888d02623494571838f078a149c2a7888e8b0b03f457a81b915da27bc219817b15ae1614232868182621c3a2c2c9ef08aa2a2c0dc8aed01fa2bd4219817b15ae25c44ba858520221c3c571813102660e3c02f8e8b07fa118c52b83ef167635022c2c0fd15ea06e457689ef086605ec56b848108fe0dac2f88855071e4044571445583722bb407e8af5200e0f9c1ef815d18222db421989ef02f62b5c4b889751c3a22348418eac837327bc0bd8ad720f627bc0dc817b1bde2b5a0dcc0fd15ea0504545813b16da295a0bdc0fd15ea25c44ba838d008a05ec1cf83a107d216120bdc1b915da27bc07e8af515f605ec5458b6d14ae04ec05a89af08aa2bfc05780e9144a2adc295c22b1a89115607e8af5016a26bc57d8b6d14ae10bc09d80850a7a11545718db5160214ac55b822b1a8a3fda295c97512e203f42958af48aa300ac6578e108a5701141c68c0288ab)))) (q (q (q (ReplayFast.packedGroup 6 0x258c2be857f16ee25742f18095048212bc281409580b2411c824894080ff01ec05684af00fe413449884b719ca250203fc8f1007e01ec11282b5209e038c4a3407b807e168416282c3053a0a6c14f828f00f625a448683d103ee258c294807f11e2012c04a817b12022f3c01586970d1e1a4c33d8b290d0e026c0b58259078604bc48c8e3512aa120c31b86450ac216044ae850519a105ee2578963138624c425b8b5b1281025648681f712c600fc4b4852900fe23c46d8890107a206943e0826b127205ec2c0806f0c12152c3988b29121a0b0c163829b053e02cc04a8923024e35b448c417b91e2258c2d2859312ba2d8c4a084d916b501fe01f896903ee258c294890d02f616045bb895d1d16251c03f8bc5095e151439886f51d4105ee01f896903ee258c03d806f0b0605ec4a08c4912622ecc4a68fdf0e761a646ee80b1120105ee4b1817b12c625a4294829d0532151439d86990ad624c43978e2f120115ae4b183b98a8a1cd45ae8b4682f712bc25b817b126107de01f902483d725a4272894680f70ae4162807b047a0a6c73381ea80ff01fc4ae41eb80f60ae4162823d03d607dc0d241eb807e01ec15c82c504820ad4745895d178a01fe4b4894112c622244a3407b807e25a401f82b50a3e16042be807b046e3bc414c807f0766379c4a088f1005e09944b1852900de24e43048bbd0f82240203fc03f00f608dc16282c3051e0b1c035829d05360a7c0d281eb04b101ee16182c5051e0ae414e829f047601fc03d8e9d1fcd0ad628c8b7682f700e47bd41078dca0ad201fc17b1c0e0ee40bd85790b4a164c16282b9053a0a6c01f89810af609042f1810709b22f542b58502820f0a645f6403f877215e40bd857b133e02ac05982b905860e142c985e3058a09042d0829d058e0a6c14c829f00de248c4d7803f03fe02541388127020e18b448c813506de20424d7c8f105720b1412085a50b261364498850316b6412c2718b651281267e2bc895c877302c40bdc8130af20a7414d85750af6267c486817b12020ee4745856b17a90ee64ae8963128e26bc047869316ba1a3c59486970e72014c71483b9128215142578bc4935f25744b182b90b26178c2d0803312822ecc2ed89ae933f0ae41628579048215d4409890d12c6257448088f100962f3c34b868f0d261ce45948b5d169e25041dc8daf0a8a24c425780471ef50ee614e829b0772267a4e1c03f1ef526be315894d0c0e235a4cfcd6b013924f634b893d0e720f7c7cc854a88ab133c22a493d80662e541ce46038c062fe249dc43f20610d6e1ad8384926f025c05b486593de181c4f5483394c2290a128c83303ae087c1284835a0620c2466f483383ae3a7412b482f877e009a2e6c98308e327a411589d885ff0d3c17f435788e20d5c2e6476b8ed6009a416c06d0229207604081149037196432788328a0f141c40e480b8ca620d236ac82b105a193441746b983ae0942311c32b158917862f089f1138517862f08a5b027e29022f0c13902662a3a283c80b0a0e206a159c64d10c9049e8098126842f050c12f860f0c4507c6131860f190103560f882b2818f03540634213842e084a212c6070753176c46b42e38056423a08bc171091a10ac5ab40c39e1a1c72033c067135e030c55f81171576019c05a900114f508e6201849f0471045e0338117016a29ea08bc117142a019c01d838d01862afc49e8939084a277c1d48bc5073e0f7c82f82e315811096058806687532a9c08b8a1500ce00ec0618abf127a24e40a080311b862f1434b8695095e0e7c39c8b4907be417c56082fd00ce030c55f8ac5213a361c564857b1db22b1a08bc0ad00cf267c08389df0056030c55f81171576019c0cf8dc3028202dc34986950d0e1c045f48b4907522af472183f5092e042461a85e115863b9c22c84250cb6160456445e180ee108c11583df154e1316023839e8753267c08389df0056030c55f8d4900cf045c55d899f020e277c01580c3157e29ec0578a15008a019c7758ac30d722af41e584c515822db45239055085e04ec34786930d2a1bd43438b49075238e42f08b888d7301147758ac3133e24f449c839f074203a41f883e91af22a9c67f822b1a8a391c09d8443148d13161e7899f0096041c4ef802b01862afc0428eed20561bdc37f852718be1a34351808f1686027412d8f11154d019e4cf8a7b015e2854025810713be00ac0618abf010a2b14262813b148e2db456083cf00ce2af4776902b0dee1bfc2938c5f0d46023c04e825b1e22426a033c0c3157e29ec08389df158a131409d8a4716da2b04244842b015e28541e780bd022e2aec022899f009600ac49e8939073e0e841ef83f107d212bc0338ac90c0e114438d87130e3a1ce45948699189e02740478ac704f2096c5ba909a80cf0e841c685810af6073c746840700ce009a262c117157601144cf810713be00ac0618abf011a1a545a484c51582324c2ffc3df073d13160618abf020e277c4cf802b011a1a545a486930d0e29ec0578a150096045c55d8b6d148e046c564858115862d0c2628aa68bc3105c22944c5808a0e3449e8939073e0e84171c3e92079046e24a86071cbd045e4cf810713be030c55f811714f602bc50a8d29148e2bec5e780c3157e2db4560842b079e096c4cf804b072a0e2408389df0056021464383e10912) (ReplayFast.packedGroup 6 0x406c4f0433580de0f04012825304ae0d6c2b6833505e619fe33f86c70f6619343d846c78ca619643dd467f8f6e1ee432787ae8ccb0cbc12b40eb8eea1db43c680eb0ec9198e1a28fd88cbf2db4524461186d62de22e9c5db00dd16e62ea85f117f116c61c9838d004a00646f585b709b916b65c281fe8b5705c46914587844a3a0224ec79f089b10543cd44218ec210843cf43f38eb232ca1f1c05311990de63ac87f0864314a44f78ca6863f1e9c3d482e187220e3c21084150ec639043d242d78b7a135a0fdc22b06f107be0f781fb004d0aa615f8b98854b35f421142a388660e341f583e514810a462c8901e84630c141368dfa845f0ff45d640dd88c203742324221880e41bc204420f872631c2105ceed1fda1bfa0f1c28b00c502060408bae839717c42da86630c5906f61ae81bd06fd06fe0e982650551044e3e7841d0842221a010cc3d0042044a0ccc66516f1045621f9062820f0f541f940f38b62077c1518dd3045d03b633a8a57020e216c2d585bb112a16dc46882e105f203b445580f316aa14040f182d903960d6c445820d1c91041e76680f381da19d445540ed8b6e23442dd88950b6a236c16b83231da20b840cc8b5501da148c42d40ed8d8a1cb4079884305c206645aa85b511b616ec44a82d70b6e23442c881e30a2e23542e7849d041e0e941488e4101da2302079c2e103322d5428085bb112a0b5c17c85b711a2164c2e980f3037e0454036820b020e216a105c20b0461066632585b511b616ec44a832305ae16ac15286c70dca0664421834b06e106662d585b511b616ec44a832305ae0a9433f87570d961c2c36481990c960b8417c85b711a216e445c85930b22174c0798321063e3b4c308889f0b0e0d8c1f184b1096e232c20788c11c8222bc1d98b250442216c117888a864316e445c85b511b6113446542e18b7222e43f7841d1195041e17a86dc81b32364083889511961d34465841b01b222e2083c8d91196041c20d88b8820f236446588ab0cbe10843f783210b5a0b8406982a510421b1c0d8810686430c84410842108361fbc06988b88e9b10843f7420b84160834281888a8dbb03cc0df881c8d5b105c41341479cea051c35686dc868722bc1da42dba1262152031c063015105e616d8ece81d70464075401782f20d7c336833f002e0cc41a185670ada3d943a6417986be19b42b3801706860cfc32281790bf217ec1e24a5785e617922b3c1cb166505e6011801901bd03ae0758178802f0d7c3368381002e17ec2fc859f172e0e0c0e18a57057e159c3248481078a0e3c20445678bf615b45f340178cda0d7c5cb83830396387c32281c314ae159c1af866d067e005c12c4a578bfa1b3c0fc86450a6e2f4421f8bfc867f0b9c19f83808443175c11082d4948f064c7ab4a43806209740474a419ae230da512c499200928561f383ef189527c62668c0693df12c482249df976237724e1c4b11ef91d5660e8b7107461d523fcc74b1932004c3fc49af983a240463e4467886e17cc233499f8c0a260615782651cf122f674488bc92d310a423246fd89ca1bf479e496387ca25765fd8f5891df17642eb83ae91db18a4310858283bb09b42988b4103ba3c7245ac25b1539196e47688ef0cb622d24aac4f3095925365fd83e5181a33aa4a3c2bf0576066a0eec43503b90ade6cb82b6928309cc82d49398856181c68a41d783ae0a0c77449318be62f6a491c2c90576090248cc47b1ca51abe28c8b2282f30d3c5ce81790d5e1b72486c14b1bf120462948dae8a77053c68942ff8bda0bfa10ac2151022090205dcf6d017608ca183c53b060e30fa480c0bf0086059415783e701cd23c621d83c4914310bc24a8e12908f05845f5421b84360a3a408c2bb051d01a603484f507651cee3078c8707c23832397c4ef1999117622e845f18311c262948b908b6709845e745a58bb633dc37845a180962d0a2cdc033027610bc6ff456b808a30c46a184548a1b183c70944d9810e3f82091c04302450a46148834b16621362282c3671941140e1b38f7289b316c419182a2868316e478342a78cce0d041c041018202389a118c5b303c60a9c11842b587be211a14fc0e101ca0abc0b44299877612246fa426b891e40da0fbc5290c2507ae29483d10e1106961f0897082f7098451540e385360a7c21f88a0812b2cac7704059965238d201fc03f04b607ac4b18059126209840714059807e096c14e8299190a01644ae803f04b60a7414c851f008607fa02cc03f04b638140bd8501007e096c2d28593058a0ae44b182611262025412080391ea2069402c84d683d73eb401f417b807e096c071c9010156069204ac5a50b260a7414c81ff0402011c26b407f80663f9203dc639115500fe01f807b012a01fc0558900812b25a42c982c505720a6c29489630afa15fc7338e0516ee25742f1823d0aae140a03fc07b007e16942c982c505720a6c03f809500b2038c2a289630afa15fc7338b7712ba178c11e84dd0a05038e02c894100660b1416182b90b360a6439a873b16ba1a641ce809307be04c4804409580fe23c404a857d1b62258a04ac8f100fe00fc03d82c505722ddc4ae8241012a24c4825904f12d2251c0f5850c812b25a404a896316c615144a08731008e1bd47578f3d128d02560158f151a0a250203fc07b007e164c16282b900fe)) (q (ReplayFast.packedGroup 6 0x141605e802686032974144c3ef1aa909ce1f68467135d06fe21a8e70820709cc78e40bb855e010c0e9853704ca30fc0df8e7f1cee0c04144850500b602ec078810102051d7621789c08dc710bc7d0452f8a5e1b8a202c3d708091d6e298826d1cd51d662d6819a8eaf0f8450d474d8cd229123a4cb6d14891d1633f89e68e5b05145f8470b887613245e241fb805e07ea383cc0d07891b9e2c2853706cd095617d82548dcb2fac4cd46498c92294a36cc4b10db11b8e21e83c48dbb09cc75a46db8a6e398236cc3e1072d1b2e21f903a8d932f5c4e046c5887211f2355c53104da3c72350c4390b0914d62198bcb0a5a14d40b18a151b9919fe29b852c8ceb0f9c1f786b08ccb1994522467187062294337c06f06de019a336c25f0c1e050c3504669885237b2097cd4f025d199e1dd85468ccb37245574649817a2f44578464787d20c2426446039b1a2b92122c2451e1d17f62c284d7168917ce30780411e520e841ef84af151a409a2f6c42b1b4a3fe22e8c35100cd173e3078bd8874f173c2e883a68bd7120c798847e8a1f14c413683050a1e20d22e2c143144916ee59e83c486f702246d641ef86f6150a00cc01903dd16e600c8c0083bb00640ee44678032119a2dbc019148116c600c895c85b7006416d45af803224c22d6c019193d141600c85048203006408042138032084a078c01901e1031e00c80c681ab006406a43ad80320eb2091c019024515be00c856e8193006406445ab803235722c2c01917c515b600c8d188ad300645db4557803217ca296c0191bbd148e00c8d9a89af00646b8449d80322cea23ec019168111be00c8baa83db00640f643c580320f12067c019019d009e00c802688db04ec51e445d84de2a1a1b3c6e304ad086e12b836704350e8e00c83a307420e7c261845d12c5113e65d869e889b35440314449828a319214bc59108890a56298825880230a5414b80108887325c5e2442182ee0f3c09d8d22834714b46758584834306840d581a703461f0a20fc443181d0f062e18748877f403c7458bc51dca14545b99096871f058c6e5843904890e361b781351029091600c80bd007a04a46bf819b048a327a001c05307961aac0018d2486ef0fd48074223928e33f40cd421d80320874111802686e7006443590930c8d0d4e1c5842b0e890d360cb8062867f05dc2478b56864704cc191432580320f146098bcb1b050c8e6698cb28623046c03742e185c204cc5cf42e1974a28f2114c2290d490b7e3478ddc85bb11f4435429380ba2b420f9c3b120d20eba0a3c2a318b103ae1158aae804b097c0334023828216aa00fc2bf184100663ce80eb003e1e4c01187a30cae0d3400c806f062219bc3d08293064a0c8c3ae877f0f0e1b9c0f982e10efa0b741bb4023807e19a41c68146803f1e7c210879d071e106c3cc8f270899006632b806f0cde1e84149875d0dce1d6c38385eb004a006400f80230b5e1e6416f8373036206cc3b580d30ec10b7e16e82df0efa1d842918ec485273274149846b08da1dcc19f879a85c3009400c801f004606c40d9876b01a21d82075c0eb06a60d7c3338567007e0b842dc435381d61e743d1867300de194c338879e81d71e84075866d0f4203ac3ce83530cea12721c9c9ff138d0b862df85b505c10e4616082cd06fd0e362da85b886f711243694359896a12dc57b43578066356218fc2bf059e0902170c31f05c2107c20e87ae85c31d94170876686a70efc1c8838f080a0d3e20480ff09050cfe1c8838f01fe103219ac3611ccd0cce2d4830700cd0cbe4e7860f13910cae1e18dd48653067c51f42e188360b82118c53104610c761c888f0854f0d7c153431b864a0c7217fc3c71f690b962198f6a85b300cc1cd42938c9e0d5a108c3d7123103ae30280ea83cb00ac1a941c9857a21ea0e3c1371efd070e25285c482ff05340bf41c187163e42076c1431ea503ae0e0806f01da19fc0a380eb078200941c1833506ca095a0e0c14700de03b433f835f01d600640118ebf067e1b22079c2d901e503b60a380eb072603b40bcc2f31741051e1c68792823305dc51e40eb871a1e4c0758393077e0e441c7811905960b0c1af835d06b2135c1bd87b30f221de424185bb081a1e2c3d5831b08dd046607582f3070204641c980170f450466075814707260f041df802504ae05e419985b10b5a11943b887b30f061e2c3da844f03ca2ab2075c06f023219641c6879500de046432c819f077e008c0e381310cfe0d7c00b81c30ace1e043ba81290eca0cac0e0878d052617b41a782ff01d61b6c23582e50c9215a42b687ad04221e120e3c1c90ed907062d881f882f30d64173832f070104661c9838d078200943cb87b906be0464173833f0cca0e0208cc789071a1e5c08c8329038104663c48557023205e43b341c183921dba08cc7af071a1e5c1c987b906be067c17881c1038e0e043bb876f089e16c43c7834f023116c61e080250b61155e1c6879707261ee41af83c1004a1b1436c85570ece0bc40e081c707021ddc3b782ff0f1e16c62fe83311c3e094a2abc105071a1e5c00c80230392037a26bc3c1077e0b341ac860287271e84037864f0f390e363d0806f0cba1e720a3c147170a14742d841478aae0e3208cc119028d0e361c9838d0b6e147426b45ad804a00642d682068d93037c1788ba08d8f) (ReplayFast.packedGroup 6 0x10cc5ef847f03062e2c204815f0522351a564c26714d92b1e8008aea9587294c0a7864891bb019c46e806e957710e455d4abf82de20f2010c15100412a362188a8c957b0e3c52746d98db227a2102c15104092aee0ab846484e7059413946e783a6099c3734ab782da3eca28ad05b0a2a3a02553ce8d05412a7649c8af28eef121c6f6460d8b8616da138c191050e1d7a100c13b0f4507561388f6302c20abc0ea8777040116263068588952310fc1e24a8f803601246988bd083bb04cc4c441d784da1aac0ee81d7199d0c6e73387f508fa0d8467042e984d2399c3fa8ce30636075c1b082e8951b021c2948ced1c152a2e30e85b694f70f9c534c3ef0b6d2986033877d027e2a1a48dca03123637f2091c0430fea0c6c156812294b71c7c09d8a548a9727bc2a54a5780861412480c307180e24047ad4a438272019a520cb290f49057e0af8c58947f11dc5744a2589ae2856270880a93bb05b46968d6c935f04d469742a59dda0fe4152498197960a8a4bbc02d1a5525d637185d092c73ffc033480b90e631f41f8880b1905257609d8a5292ab050c09e8a3c929b163c5bf41299752101c2208128921b37b4033430d82d60c32354c06704da08c2101c0470fea134c13481d3042a080a12bcc5f0d523de46e14231860a14c4118890d04ae084400e8d3e8ad723bc027c4cf009d061607082eb213e06120d1c52f0ad6068c64144e187d2350a027ccff0f110136027804d06961382472c26311c9251e64584291c42426469e481d84c620723d0c4c30f4231f249ecb5b09763ca464c872f1263135c1b349198856002a102c2af0409008615780211fea35fc73b8f4505a923c630784b71b2a380c37883bb1ebd0c361868fc6847308e480748e597760eec40e48dd8c12182c574489784c2225a225c44b1b2923560bf8a4891a3098438848cd87a61182083c5c7020e0382229c49508a522fe21485848297057c21c83050296398429c8d82912f12dc44b48b982b618c245ac631061218aa3f7c77d00fd0ef61c483e107790dee307838b085e0dec36886f70e261fba458c10510f700e443d435789620d5a385c70b19c522be6608ea0915b2f5c529486b82a621aa453cbef00cd227e0178d2a913b019c5f78a48801b09840068b8e913705ac7d84897927a38ba44acae71bca2baa3acc75917ad224644b868f11c9223e0af8f829117046404d40f981f2310a442c43902b222145eb48878c422602442cd7f1e4a3d723acc4390086054c6bf875890f708dc84a486b96d635fc11a819a90d30f1c81442c5858e0b140358568833b22fc0ce486387c2417a430c3e110b7330c3a947f3875e237c3f9429980a6021c1e3875306a633ec14c485587ae0f640964831879e1e76015879c905f12cc76c48278da61cf42b048219c863e8c3af4245829e3cdc12240df9752037c073481d828a39cc224481b8b22423240acdd91a0d114621584890c1e1142409c1090922108a0f3c42b09b9037e5b980de801b00340f3480b981a25522d8c3ef07ce16c23f9cba91f491fbe3718d6f08ad1f3e80e8c628f873a341d646338c661fdc26a8c308f7723bc4bb47b992ea190c2fd83c483fb07f409f8b808f6f041484a4095812a2f3a3d8c60b0f6d1eae5218b4b0e591dae71a8ec11c151986330841108e5044e08987b08297052c806470b8fea0cd619a888e8dfb10f438546e78ada1b9a192c433064917a61e486fc85c3022c17043db8ed62a4214dc29b07b513f65a885e887830f0c3d543158baa0c521b3c5d907810c9e1e1836683c7204c0f140f3864e03ca153c2e7054d0a7e021829e837300fc0dc44f789fa13da0c4cb030311078e75181e283bb3ddc0ee41eb810e07aa2d6c591081106762d6819c8f6f0514709465585820b4412040d9918e229432a80d887bb20bc1ee477193c61dc456c43db8c020f6c2d447b581b21ecc4538e908f67232c464864d118d1ec644287d08f5f100c44d45e996fa17a410047ad90c6193c32c88688f5718047a042b390c60acc430436b86d60dca3d4c033170d1b5636a881b101620c232dc65b114e23ac32888b08f4f010c671479995ce27a46d38ad08637074c134820686332b9c4f48ad10f32287a18ac5bf16f50c4e18a83130636224418c889c862b0db418a8312840b02f4021820501cd1a6e02583cf19a21a6c04e436f916a2f3a196ccab179d03b630580ed06de05ac81c832c8f4b291471a8a0e83fb05c409f81fc8f472db44c447a19906350a3cfcea51b851e76025802287d70fac4a642a1806e14120f4c03113ba07a41ef82a08f37354c78d479994a22bbc09d88ad1be1095613c82548f2f2ab43cac25d00cd042e02182af02b6042c3f94793828a38cc5a58c92847b12d41ab4213842608f23c8c42f027636ca0fec49303f904660b881188f1f014c3c7440b8202102a118c14b04611e3e7e18cd68f1b00c4692478ba0aa370c51e462f84563efa26ec1412121111679985a3088a164426e42978aae0a5c31747899af60f123c3c22b15651e1615c82c504823fca3c1cc070ef91e0658e8b6d14d11dfe05f80268efb098c0334779827626223bbcb691fa11dd67ca80668ee70abc0ad88dc843b087427f4771828a019a3b7c1d51d011db61848c831e711dae0a0813f16091d9e36d8ac48ecb3d74033476382d61b223b0c1d3004d))) (q (q (ReplayFast.packedGroup 6 0x2b5c5c68af102d61e3c4564977888e064c1e8803f15a616cc3478b29171a05ac5eb8afb20fd22f65548389009600fc5598933125e14a40f28bcf13fe3cec5228de115f62aba3d2c57d016a05745d9899b134226ac1c0c26107010dbe223819307a20dbc45e8bb3150a25dc3d28a6c92ef2ecc45e855b14da25dc01b8a7d197e1ba449286f51d42015c53f40c7806e031a53dca8514da23868168a7e917b2ecc190ca6d14fa2a1c1308320889f204454a436f888e064c1e8815d176622f4470836f0f4a2b442d5853115de290c723843914a205dc71a844f0129290e5778add11be291c3a947a5805608ac61c886f02d616ac5eb907e86df2ac455485ab0a6229ec72387a508721a745228c5f06de37bc3148a4294f72aac4498ea1148f10e47de86f691c32384149ca4705262bda523cc3910222b4a470c3d1010e2ac4554873f156522f65d988bd11c202d44bbc9a9134212d416c86e90dae16ac29883c5134e10e44c4857f15c601ba45ecbb302ba238405a83d1010e26a44d089ab096a22f2470c0b51335237e5778add0f1e2942449caab148a1e3c5574889805636f200acb7d1dee00523d2c5ab08fa2abc21c87a48e8f268c4d3878f131117de53f8d0b15050ee676d8d0a83bf098c049415790b600e40cf8bb303be055c21c838f1a962f2c2fb41df81620f440cf803d02c61f9c0ef83b9005a1d1c3aac163033e2474524889f0eaa2af23a3c1090e8d0ee605883b903bd1d562198754902b040420343b99b96096c4d0826f135614a425b83b883bf266c0848aa9148a00bc0ef47c382da293a0a3cc05028d077e0b68e6282cf26241f989a2828f051c5078bb3142e372c12d832104de28820a3c1470162059c55889a915a2012c44f8f2d15de1a142d586eb168e2bda0b3c1470a9e059c1c3823f03be12d411f8f87064226ac115885283bf2684569822b0966214a0b3cab31336077c5544147816201040cf855b02ce0b140a38ab113522b74084802d1b3a2e2457a8aee828f1f0c0b183ed028e31644d1897715b5051e8168d8d11e6051c4d347c382c60fb462c87599556363455743f387e63a82190c03506411d1e0b68dbc8e57403c3e18e8a807300e44f2447587ea10a423a46c39a1a02da35ac43f08f9015684483b28073216c0cf8055007202da345c19f016d109e24d84268ce310e43ac8b391a99158e62e804703e60e7c26183d30a23101c253c2cf09f2237a01cc039046e1604037849b1eda0f260cf8670807300e44df4057a01e3a2c02f83d8807300e42ad8057201e3a2c25483ad072f23bc02f8e8b201e156c1fe83c880af0e5c02b89e2872f00e42ad8397201e3a2c02f88ef07b312a401383ad07b20f2621984a916ee0f147b784a7057a0b2410c8d83019e385a1cbc03917660e5c1e489e2872f27a41cb89e2879327a44f089eb13ce2fdc2588889102a09e412d82251e2d0e5e4f08ea113d612c437b85290e661bac2a183970c0a3fc202ac85b033e015405b41df9ffa2d3a097c365025d01d6016807480ab216c4df80550afa077a114cd8d13c5077e02a819f007e27ac48289d903be403c74586170b0227840378389096e126c11489e701822a344e0422989da1604219852d07fa16dc6c185130a2e0fbc0b28b9711c219bc42241df93b227ac4f18bb313c22d1c35a86e90e8e279a02ac055137d031e8078e8b1d1a1a2a02ac55b00aa031c01b803f120a278c8078e8b1d1a0eb4219852d051206e46a340c7976601542ad89e31d16017c74684e313d200dc1c389eb13b227841ac8529006a1cac0ef8225018e020a02acbb313c2015c4f489eb120623fc02a89d880af36342d589e680ab12d401a84e5079214a428880570ac632dc39585610d860d5410680550451077e653889303be1caa0e8c2a117ae35340e88e9a92d331bc6eb8ea090b7064c54080b313ca064e0c9885b138d16be62c85af1821216e0588dcb04b62ecc4c78a7d005e153c5438e4f15911d5653d8c588d9329fc3c78a828c2f2f142898e8a832702cc0c9438187a2021c2948389168e1864374860512d21b420c9c1930c7a185c4f341cd808605741f386c901be2dcc20382ad055e0b2c07f838103991b2647783af0cef13b42d846178ab6160430b46118c22120231ed00707ce057401f83248c2f01bc2ecc63908bb123c3dc88ca873b216c4f1419383262a040c980b313c9064e1ce8a850d92271c6e58bb304b6263c53e802f1fca11720b3cb5b008207cc1cf85c30bb23a341f28101080e14b42a69067094600fc2c1816718fa360c31e861702ae2f7c0c98a470bce19da364c0b1138d1a2e79183ac873b02cc4f480b50eaa2ecc0ae89bf120a260c4f0808707a21cfc4f5839d02fe2704482857f00de1a2c592439d930600bc02585cd13b221bc03984b502d61a1436486eb02ee0e7480a89e6964b279c247876a8eab00fc4df890513c6260c750902d0dfe27643518755165a278413c8e850fea27aa39fc4b10e7d2c8e3588e46951b0f44546473f871214a439f8b4e951b123c5464b1d82ba2bee62c83e706492b8e2478e0a917b0e242948b470e7f1bc437487390da23f4c2148fd48d1710cc0dc8c108c23184423f40758bb601d213fcee5178a3b6c45e40578a22158c1e484e50a5215841aa8cb700a6015c13f451189621cfa03ac22b096601d434585108307) (ReplayFast.packedGroup 6 0x2ac41908a7914ee14a421587a5082e29ca1dcce89077108c60f78193046210b4113857d06f30f445368a7d15020de4543442d846207bc361819303de08c4113842d14da160401f844b089e24ac08f444f807e00c482b892d023d112e4c98589153510b62c08bc51dca34345368a81006200fc4928a8700de14a41308607176a13ac170823d8c8e019a118c1ef044e08c4536823d06df2a144c78c3914f908f60c981ef044e08c45368321150a00c453e84b507361bc4374867d0dea3a8453f85311d1641bc2bf84e305c201bc1b7823c86f30f84225423183de08c405b4319889e2a4a149cea10dee1bfc399868d0b422664130882e84633b945e285c3007e249411882fd1acd08c64928a85007e29fc833831d078a11542148edd150d089e4e381ef832607bc11382310a020f441498319016a10b42ae83790afa0f441f0844b0ed205244d58c871c3a1ba412d879516523c14741444b871200c42948261096e112a1bcc05d06f115763a080310e0910b6554899b126624bc7808c8686f315f457843198e922b32149c0870072279c4f08389016a260c64386e9085a356a118c55b016a1cf4149855d06f218bc2b087710856122435487990632096c11887948d530f84019855b1872166c6ff8989028a1aa23b8caef1872269a317c3e1155e266c2448c870e3e166c6d386e9028a291412d8b2900ce3c147f4455d8aba2ab2149c3d113422b445548acd0c5e00ac149822b029221bc6a2816b028a37e4033473d847e00e44f385cd13d227644f083e1091212d442f901910b919ee5778ea115b5089e11381ef032602d433d873d0e920fdc5b6857d0ed31c7c02e895c8e932ab402e857d15d11cf64d08aa9159a1cf43a0c57d15a51cf60158705a0ae1a6e2c0806e8cf70f4404380390cf327844c18389190e1ba45b689c1085e1b44216c5290afa27aa113c1ef032602d4113842d0aba2db43178d29131230e4528462f93422b443178a488cc304ac4c44561852626a44d589a104c201fa2aecacd15ce30e44d2442d955a2aa41fbc71f02761d22113c9e913b227840fd898283df0fdc0c981ef085a00fc05a86610d3619ec113858108ee01bc3d580670c7223bc244855d0ed615845298255861209546f6422788ee386c244842b0062021c3828421044e252456f8a4b103a011433c8066844f122421580870c26089c732852900ce05ac7898a528e0b268c4d584b905bd19ee4d2870515b216040378639147e15861e8852904c216cc34b8db10cf612bc2b083a109c6378a382ceed0dee317c02285b31dd62ba234dc03115ca1604037905708ee2bc233cc777074119865568aaf133624d42158489009600ac2108a45008a0e841cf8eeb0c8e2acc295c81d00cd121e294826113bd0fde0c981ef085a156c01f83f7016a0de420bce8d082e07ca239c22b10a1105e022839f07a620521bcc3d11c36105c243842b09120de4018847313462b74115842110de3514525816b026237e43b8447389120f441fc84731d423bb44d4447388561bec39284730c72142e2bf806e86f30f44558899b155609ee3d2827b1d42157c1bc4487934e2b6c557902d15dd105e70d84170856121c2858adf10222b72285c3d1010e1d4c1a986ff0a521a3457b85a11355121e5588ab31dba2aaa20bc9a7155e14ac57743f78ab625445568ae5006202d420b86b7134a0fdc34d8ad904f214c474681f3052a33ac30083d71cd110b621684770072279c244842b085a02d44c183d1010e27ac294861313c6160403788650c72015427185610e7a1d0438a87250e0a198449c442d807202d411f85cd13ce122442841ef832607bc2c0857d007e10b4243850b006201bc82b8965023d157601889ab20ae01ba285c57d0b022acc0378453892a181c22944878b0215f4216806f10ca1254229c8c90aae155431585bf183510b601c8aad016a15f44d2858915d107be05a823f090e07bc285855d08a600fc2748961085913a611584e888a700c405a803f11e640ec214843f1b2e26243bc90550d2a2d2460d857f07be114c037455d8a1600fc49a842c8a17142c2ae846b0a562bdc2c4c52904c216cc34b87391de61512295c03107a208ac408852b10de04c409d816b0c91157605a89a9102226aa285c0b507a2021c4cd802b15662db42948bbb148a019c217813b20aa056c34787690da107be05a823f03de1734274c57f10a2125403741ef816a2764274804b047e0f4404385cd13d227ac29484b310a21dec5a186850e6607ba274c0b51305121e0c98039082e00fc4a8842d8a62135c18e8e68882f2ab41fdcae710222ba21fbd02d15cd0eae5dc8c4e874f133c1f88c1a84fb10ac76e425d8056097213dc3d11d420fe481a412f9c1204bc241425d87160f44043842f027641542a8868f16521b442ae87f0844f00c404390810d1e014c1c580110d2a2d2434986870dea2ca412e814507a21fc46f983ab00e631b4038827b04fa0e9c1fb83fb082e13a41138a2b08b219e4216858884ab121c285411f808a0e7c1d084d71f2502865948b270142095408f47a587a2021c1c58d911d41142e0228fd7190630c21c0c6cd1b290dbe2ed850a83270dbc1c0844703261e94536857d00ba2a1a3d2cbb314f90e062be844703261e940ae8bb30a02156c45e8977070200fc2c0806f15f6176457848ad997a)) (q (ReplayFast.packedGroup 6 0x5740fb89a302fe16044c48a8d00dd07de1c480870ea61bdc37586d318f22e6a0c0c0110132067c42d850103b600fc4d38ae512ae254c4ac850e829706040be8099033e216c294838903ee012c6f0814b15ce29345b182159d8e1df20a5c1db07a2021c0ae873f12be25844ad81e514a2052c13e41f7830205f404c819f10b614a41c489a5135223cc258807f05b21df43748f4b029626220c0c17d00220f4404389a715ca2bbc0ae873e82fb02cc0cf809903022b4c0cf809903de060405a801103ee05f44d0804b00562b3c21584890842207410a806682fb05f40cf809903de060405a8011046209ec5678acd0b02067c04c81ef03022514037814b091e1dac524427b91ea26cc47b84bc846307dc0be8501033e02640f781db030202d43be89a1179e250c49f81e483ef067c04c818113c105f60cf809903de060405a801102fa07dc4f089a1009600ac5678421042b3b1c52441f793c207dc21584890a5507de2948bbb158105f60cf80990302156c566817d0b06067c04c888703dd05f60cf809903022b3410a823103ee05f46a68f21174e373a118c19f0132060442d821503de2514033889111a905f610a8099033e216c0c080b503ee2b340cf8099030202f40a481ef00861df4008843918d23c840be8d610c3a074c282806b057a179c3f481050d22268210ac099033e06040088ace83ef07dc2188a4883ef2b4476e8aca83830f4404385290c1e0ef2008c0b30022067c04c82310ab62db40fb40118132067c0e0821506a6140413d83e100660e2411881db016a0f440438b9b0dd21bcc59486990d1a147c025871f0fe2004482a814504f2246c7b080668a3f0e241e88087135614a4368842f0f450d4e04c819f038202d410a827b07c200cc1188b9b0dd21bcc346835300961c7c70e8071178204c40a2825b020a08943ba435387120f4404389ab135214a403f86d10efa10bc330427b8132067c0e08181016a00fc11883530a02076c13d8b1d12962ba44a781e5179e09f43c1851f1ed909ee05a803f04f5085605a819f013208c40c081c1007e0852287c1e504fa12f648084bd180d13ae023863288e70e2c4344461808a118212fc3cf1115053612f88f0829705340a5441f8b3e107a00acb55002911262c9844881db050c07641cf91de073a230cf770a1d107e2ca841e8747011c1d14353842a076c1e8835313522b9c4af895b08663f3a1a9c55b04f62db40fb8b6d163a012c1c483d1010e29345748529169e1bb468e427b963a269210ac3d1042a26840158b6d149204ec82a8d450d1e089459487f104f23db43fa806709d62b4a12ec8eb117220aa0fbc1d303ed085658e8acc83ef1fd413484d7066a3a0430a41c18072060409483d1010e00fc05a867907a2021c4f080391306321c374838916da241401c855b138210bc36885270a5227ac3fa826909ae0c7410a86151ce21b720c0c1290ab6060477881c106a6156c7788563010e2ecc05a825d04f62b9c56e8af703ee2bba13dc02b04f62b7c56c847309d63b1c033427b80563a8459b86f7044a317c7b6827d15e22ba4215848904f509f63be8bce84bb26ac4d189a7134a09f44d441c19de2156c05a82031de2011c2ad81c116da41b405a8047058a3bc42308ae713522b7412e8a5088c3135c77880470ab611cc62e839f095e130c744836708c111ce4d18adf15b2292c01584eb0276019c7c78d4488c334244b484e51189113e21989808897155c31544498b1616442c683f110e510b677b8b5110e10e0631d8d4f01c9060e36086430bf611820afcd470306057c2f88c6686f310ac244881c86df14a41318866830304a42ad8ef103020d4e82e820283033bc401c855b03020d4c2b189e286a700e40c08ef1008e156c4f181c183e60e7c62e84c3007e24c20c0c9eb1de206045b689eb13d21d7476e41818a52014c1e8808706a6279a097c181087e04ba0c9c4e109ae21cc6098c82825304a42be8227032607bc1bc812908ee064c0f782310252089c540855b03820efc05b41c183820dbc4c78a83150e021c294861314fd0dbe5e28ee515062a1c1ef8793010e14a401f8067124a29fc3238eef05c21c4c64941c194ea070423b8a78838329dc244842b123e24842ad81c1077e2634025802b103a108453782551479070629484890856247c49083d1010e29cc0e084b90c261c84389898d1aca11245e28ee50232191c537432187120f440438529070104a611881ef0326089c094832106de29b2190c1290ab60c84540842d00be3a340188a7d15060f8421584891bfe0a84170442d806229f41dcca8310c229fa190ca7514ee29c4244803307c2166c4308a3d14e60a4e02f8aa6825304a4149803106422a041dc8929124e2a7c4cb804b084228f429880450f120e821dcc23f1506263c24484728643156c1df8bc51d122a142ad83bf1dca3b6c2fb43199d42342437b83f918be420456042938ab629d448f8ab114ee10ac2448293131a012c0158421147a011413d8a7303e60e7c1d083d30ad509ee1e8827a852729dc558855b077e2f1477283b914e504a6190842d08962a140948a871506359c2158edd14fd04a62ad829306323a340f9803107a2113c11588111a8a21bc0228131106605ac0808128889f20444cc4293810e0a4c54f8aa103ee265a225ca9910222a6a216c55b14ea) (ReplayFast.packedGroup 6 0x25945298bc51dca000c00084c307d22b7c29385a9077e10f47234239889200fc2948001131224745e28ee509860fa45dd8332844f125c011822715a63b1c0f74227807e02742248227135625945e28ee509860f7c1f485a920be135c57842278a523b1c5dd806680470274011822703272b4c0c98a48844f00fc02283a1073e0f7c1f4905f044e135c11c89ab12ca294c26480031ace2b7a11cc03f0a52000448e8a4509922044528422795e2293c0c9c5290001008e24b809d032600fc4d0894515a62aa429488111bba2b4434780231232014c56782391595008e554803102820f440118d23043f2b3c0b5843f1fea07be47280668327050401f804507420e7c25785c307be0fa482f8193087e16dc6f6896503d707c40334193895e00fc5578af112b220440f8823d15dd02760f781eb0326004404c85610116216c64386e90de62ca4346804b07a2027413c87f514da2d0c2be8a8483df064c0258f2d0d0a1bac62f802f07a204246de816d02d6227c83081eb0132087c01c853b03dd087e3488def05b22e6c12d8131027e12bc1ef806712e62b945e98a4c83d707ac0c9838900220f440438099150e14a42b0808b044e216a0ffcd4d02a63faa0f5c19300963cb434286eb18be00bc1e881091b7a05b40b5868d113e418400881eb03de2f5c6e48ae483df02640c99061005e0f440848dbd02da00fc1ca8755149907ae0178389013200e46f78bcf0262096c53086491f062d1c3a681ea832700440c98a7d0ac2064c00881ef03fe03a453641ff80823bac5428925007e156c470810180823bac5ad839f03e63a341f4810108aa101a0f7c01103262a1c0f78a6d0a52158404c84d110b6012c1e8855b010e0dd442380671de2249401f8a3d12aa0dec53f826703fe158a0f7c0110326158402081ef0132134442d8529124a00fc025835100ce009430785490e6a1cdc3438b4916862a141d0839f09760f7c641845109ae2a0a0f7c4af0741068e04c80b6832707bc0c984d10132068c5668157980a055a0d1c1a303df064c26889e08347064c0f7810907a2125c0ed8a4902aa068a0f7c193021213441e8851f159a125c0ed8a4917de068e03381431a5e07bc8388ace8327064c10f908b00da156c04c8203007e064c10f908b09a201b41e8851f048a2b9c55689510d6e40b4016886f1cde2b640b68ae5034610fc526424582120f4482984972116012c13a8067028634bc0f7816b0cca143c5a1868917d230d42bf866e843f064c268806d0ab6026410f8029005a3bac10189d8843f04241e884d1013200e482989c103262bb436589e68327158410f82451de22ecc573884712a200fc1338beb03a604c40a78d2f149a0c9c57283f303262b62122c109092e01b400882448a1f29446e48aee848b3bc45f587eb213e2d9c0688bec843f1584268851f0082091410f803f00da0f442ad8ae7155a1adc816802d10de2b640b681e51499087e08483d120a6174424b810907a2050c69781ef02d6199410f8ac2848b01041d084bb073e170c01f810907d209145568951005a16a4576833589ae2b92122c041073e0fa41d084bb0b8600fc084801107a20264829833512ca294c12284d70b510cd608483d120a601041cf83e9074212ec2e1803f066a0e942878a45126a1d6479b85b6866b04241e8905300820e7c1f483a10976170c01f850f148a0cd4555456180da157604c8011016d14ae0ed8a508a3f026422381568a1f087c2e844d180da0044260c099077b022c05b438b8ab6158c33d436187fa07da1a9c16515f507960f9839f11de3a341d0810107a6170c0f2433591de3cdc591427b9de2158c13d81f309ae0ff447c81f68607024415ac6bb1db1098e09f82630c122ed2151c13f1706077a147c045074223bc6cb81a284f73bc40238563073e23bc15142318ac6135c3d08c5c844f321c3748b290da210a42178a3d1b02371a10fc60f0286125c0168d1f0d0a1c5433682b508b107fe0e98327032507de63e8c5c83df34b45c641e58d6208820edc13713b90286593811d0141060e1c580870bd9052e09b816d20423d9a008c14b033e02640458010830302f44d188f318aa019a085c043128a292403380bd02160c0c63a401183de00442ad80d482fb331c649414b802202642ad814b01ab010c29882691cce1fd40e9870b06c20cd426084d1051e3db40ff82d1057a087c06a829b0789052e0cf80990166089a008c0b3030200440be819f013207bc0a5818315e212241f0870f0b3605145298ec71589060e0a589ea830302d40a5819f013207bc0be801107a2216c578809595d225944d5815d012a294c21c817f1f7a3f2456f4095809600cc0bb80951a462224437825b027204141128f951589052e0cf809903de05f41c4801107a2021c29480b502960f840c08033030635dc6ad8861028a1ba4643803f1346019c4798cf30ef1060e1f0852907a23874835877d1d8e293a0c0c17d033e02640f780b5029614a41c48011010e279c6ad86e9190e260a0a5c17d029606042808099033e216c29481db071208c40258de10306253c4a58a4d03ca3b1c13e418382fa00fc294801107a2156c0ae81f704f61604037848f0c720d4c0e6818311950d4e4a484bc84f70e243be827d1c3a1a3c1ef8dbf09b108c60be814b030202640cf885b0a520e241e889a511e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc6f7868f0dae00dc01f801107a20264298819315221e5c57283e3092205c456c900f08ea34ca02dc16d085e3d9c0508712801700242ad809901aa00041f0849700120f44005805b048a270409b816d085e3d9c389826d0141016e00083e10012016c0e389c08017000404f812d13b200d47ff8151017a111c2ae803700020e544f3800b10c2149c4f1900f1c8e0c1442a81f5020d04b60008e0f02821a545a48669185d027e004800107c215741e880670286016c096809f0d6a279a04fc1711e0635cc04f412d8012125c00083d10a622a444f381710856002c781855f1b09016e0338e0f0d2a2d242e2850a80130274004805b016226aa02dc009011602640ab8009000202740c180090162002402d803d0a5202741e889a5092e052c4c48097829e02f421f8097025a09241e2405b8116026402d81570262000404e80b1134e269421583e102860c840338ea71335016e045809900b6055e223815680b7000404e805b03070f8411e405b810e0f4400085290712027405889a71aee2692004c0990012111c01c800103d210cc7e6800903d210cc1e2805b12ca157401b8099088e00e40008033007e060c5298d2515be3a2c80783970a2e14641fe851315f616dc84a83ef104603442e441e980b60264004844700721574000801115e23444529843917ae054c6bf819b01fe403c6c68ade80b7002401f805b03d204c457d41e98012016c2948099088e00e4000803303d20f7c1728d470efa18145de41e98e1e00020c1c3d11a9a054c05e824f151e009a02dc0990012111c01c80010a52157401b838900220f440438183026204cc09f806703d2016c25b82611bba376c34b868f07be1ce4368854908523c7a0f4c0370022026444282af149e037c8078d8d1495060e04c8009088e00e400085290aba00dc1c4801107a2021c68e8def0d2e1a3c34a87390dea1b445f4842900ba016c0f483df10d6060c24881711a221d4c0db8a511162292a0c1c03f12b22bbc25e80670306410c03741e98002002404c84470e1e00e20c1c1831a22160452841838b022bba02dc03f01322abc6888193148900262ae8001072a0f4404c8009007227ac24b83e10a52052c4e0800b13ce10fc02d89d90306050c486405b87a2026401c85290296270421f820500ce183c813871b0e7214a4482803f093e074c150805b1f3e30f20c1c14d1219002e000809900720e241e8808702e2060c6d0837713c500262ae803700220914574800915ca002c09f896305c1002e0008d1d1bde2b9c34b8739001608dc7b6806720861a6a005c05d15590026000852907a212446888a4d001204fc0338ded1d8e10a4556800b05bd00266888a4d017a05c40198def1a461a5c34786950012012435e800b17d2141421481b703a637b40828aad0efa12dc0f44245a00200020b3c9a71b1a268a093c52f0a6213dc18e8fb91f190406297803d16b60e7c0f984bf007e0d9a062c1f311de169c08040bf82e23e0202bc0451d8e09947b68c07060e1e1418f8655098631f45d78c83017e0a7a011c0bd02a20c146d4883505a60b340934001813a00040118057016200f4775803f013a156c47989a90202027429d816680470004011809d018a08f605889a4818b022c04c81568047000404e802300af02c44d040238162008c24b803d013a0f444d5852906ea26242ff814a804702c424b809d07a226ac4cd85290046262409b816d18e61c4c4ba40238a5202744798497007a00fc008855b0132053c49b825b00ae26a425985450e621bd4750802280af00f401f83a11e5217cc11e40018ab6026400080d5013a00040628245134200dc56689450022156c2be8ad104f6015c524427b807e02640c94245848a00fc2ad8bb312a20bf457283bf1b1a2b62122c09d03cb2ecc4d240c5800200fc04e855b018a24144f0898305fa279c1df8228818b00042ad809901aa0f440628aa90062370c347853116522c9c3a78a4903ca2a4456741e58d2a2fa434786d70282125c0b8879b20bd03162ad80451dd603145e28ee507be417c0f28239807e088c17e891d11de000c4a442239dca0f7c82f8a4f077e000c56d41e5897e0114775803f0ab6079474486cb155e25645778adb1db6118418c40c5807e02741e8855b133626a40188dc30d1e2ca459386f50e9e3a844c4802383ca268a000c09d0022156c04c80010072008c0218223134225145698acd03fe29240628ad100af0fcc02b8aca818b251401f84bd0efa019c191889115962b3c43d8743018a2bea111c223044f2ecc5744223807e0044111822717662f14772895105c212bc261830319060c1c3be42279de200fc04e855b135209ec0b342239de2010c01f809d07a2074c76385050efa019c024813f01221a3c59486f51a4e026c1c5816b09ae10fc5eb8bcd182626946418ee4804700fc04c802313422b4c5548acd006e20446ee8ad10d2e1a3c39c8193149204cc3708acf15f616040b2806f2086019a0c9cf3b17ae353405e815306162bec1114023807e156c022839f07422ecc1f48ae912a2269455683fb1bba132434784d716522b941df8d2700a62b62000c497007e02741e8800113d624144f089830a522f1477283df07d2052c4e08023087e1832011c09d13060f442ad89e7077e060c4f14001807e02742ad8023044e064c22482391356) (q (ReplayFast.packedGroup 6 0x3405d900115a502ee006800115fa259401f80bb1dca0f7c82f8af109ae02fc0768adf000615b452940eda01e0d846b340bf80022bf477283df20be2bc45e285c312ca00fc25d85fc8177003417189aa812300fc08e402187423e4c1cf400d8002003401984c101da00840998e451a22349468e869517d202445778af915ba14b42b28e8a812300042c0857900de2b8424d8e8b006e2adc27686af0f6d008600684c101da00fc00080bf03a2008404881ed0e221df4350891d017507b656e8d8d15ae2bba048c03f11de1a8452880910e21008601f896d14aa2be421c80210e2107461ca8001070e05ec4f7857b00de126c461417b956a234457c40bf8af205ec00684c101da000452a80bf15c2363456b8af2817f003426080ed087200044b6803f00663a2c8078e470b0213b4293806f03a20ff46c18263017d074600684c101da0264338417b801a00042bc805d156903b6019800101da04cc7228d251a3a1a545a48d69112a2b62076c0ed000207440bd900115ce293438886db0ef905ee4f7817b1e5e22544688aac83a315e4076417b82f601746ab8aac82f72b640118aaa81db00045634083949e227c4c4402387c2376a006c0ed02f6074401f8023128a0034041907d012302ec3be408382660c8c0488acb0d1e3a2c3708acf00bf1594296400d82f603b40e8803f004625140b68acd092e000c217801115962074082805f1bca019c01b808315a2089400680bb15510036259800c804705ec0118a4883a305ec0118a4902b226820bdc0ed004613040e88ee5178a00fc5d9817b098600ec0f6895115b2320c6c6833483db0f7c01f800320be2b6c4a484d7190500ee77283e9178a00ec807805f11de28940fa8ba903da020a0bdcee507be07a40f8849702f507c6556878d15b105ee0998003085e05ec55541e99bca359a0e8c91d1dca0f7c5e285c3007e2ecc1f48a4d05c2303424b905f078a293c214843d145631f41308a4481db008c0008ad501da3b945e2803f00022ecc1f481d112da2bac63e84d7044507460768bb31dca0f7c0008a5505c22bac55a8497085e05ea0e0cb1700062c4a076cbb301d9064e172806681db000452a89ad01da2baa0c1ca6313720566099802b1a7202320abc001137a2c5c53280ed8212125c00840bf82b2019a04dcef50ada10a440e8ac080fb000417189bc804713040ab802300fa251404d81ff1599026e03e8945006e00fc05e849702823b1c033877d103a3af41db842908561a5c3478695159e1b7c5948be901da01bc31f8ca5090603fc0b5818d036e026c11981050092020a03ec03f178a3b945d9814b1de211241f4807d12a22b6424e860280fb130c257803f017a125c0a081f100ce3d740a8876d09b6175c4b0850700fa07b2011c157098200dc01f8099004602fc0c98acc817f2aa424b8141017e0e1c56884b303e2019c0a88828817f125c6ee868f0dae2ca46f28acb017e087c6c94023806e00fc05e8bc51dca2ecc1f883e900462ab44a88ddd093a30343478ae5078a2ca479b8d270092083a011cee507e20f7c5e284af006e02f404c8497028207c482f806702a20aac011844320e6084c2f384a11522141c577402387e212ec0114157898200040ab8ad5007e2f145d984af098625b4575876d092e05040f541578982000456a8001178a3b945d984af07be2ad45758261092e05040f884dd0cd2019a0a5c4491dae107c47783e9101504b62998c82825301140c9411d808a3b5c47783a107e20fa424e907500a9027647782548043096c010877c802305b412b86b3156d00262d98c610b41000600080990012216c04581290ab6035400880010132002442d808b025204745438a7d150200cc04e8a7f025a2a144578e28825b2a1c492803f03fe12f451e877d00ce04e404986970e723e1434d409d802200240008a81124a026442d809d011604a44c780430ab63a2c02f900f07b2004404e80010132002442d808b025204744c7805f17862a0453e8389150e249401f858110f601bc08681d1147a2a340e984bd1506033c2d7411d97662a0202dc4d700170d840f9400980020274008898f0162004400089c7013204a404e898f088e0f442ad808701aa2a1c2948009147a0b84217800b14fa0e241f0803303821b4403386e91f8a301a005c011000202642ad80d5150e14a404e898f124a00fc5e28ee51de2130c5428c830f4a135c2b18a7e8013074c05e8ec705421d0c3be8067009229fc7e08a7d178a3bc42578709150900060008009001602741378dcb0479000600083e1092e0474004800b013a0f441378d130262016c0588988823b002429d800a814309b42988e8b0afa12a477488b31d85027e0a880398a6209b4182875b043637e2005c009000202642ae800b0072027c08e803f001200041ca801107a2156c04c826d01aa0284314816515f61aac2bf857d0b320654799806f0c861b540998a4f14a205c431c85db109902862988a4d05c205b4722868f078a10a4050411d806e0e5405e81510556054405e803f04da3cec1828ded0eb637e44a882510a06041a04fc099001600e404f80010012019c09f8def0d1e2c9c59483d1025a14c42d58a4d078a05b46db8429023904b6000800900ce142c09f8def0d2a2fa40fe87c31859027e04c80090ab6035404c800b00721574004800100ce) (ReplayFast.packedGroup 6 0x634000812d15aa00045638182825b00342d5812c830700044e281c713f104b6006857d001a00e40c6812d04ea06b41e180991a26058c06a826f088a15642bf8296829f000456a412d801a00e40c68001021a02640ca857f025a126c41e412d825a2802094c00114c6297c830898a822f00040c1407d83421ef40a7880680a7403c1d68e8a8073003429d8038809f00045758af3022e2b8201cc039001a1b2c000818d00a600e40068129017e013c03e8d8d079e26dc3ce8b1080fb000403e404f808a11dc76b88ef03e60e841f485a7009d02fe0008909017e27e2094c039001a02640cd8cd50251066e16382c303363d1a029c00d00721b2c029416d92f225ec17e405382da00e4006818d000241745e28ee5077e12fc26783df038202f40e883cb00a636344bf897d162e2ae4641814100620c3469141d19626417c58841c1800227e44fe811713ed05b6006803919aa0ce201cc18d001a00e40e086b5000205b40e88b0b161a20c44da41d180020744830889f162d074600089bd10c626e20b6c001130a27d444f89fc8073003435a81c1031a0034000803902ce2b5409f800100662bac1f08d8f02fa10a4699816c82cf00044f6403983820634006800103a200e458581e902cd00e60c6800d000202640ed813100720f6a0edc00d031a000404c809f03b507a62be829283b700cc5828ac107c205f20e8c0010132027c4f941c1887206b623e800c831b15d40064011892e00441e7905f082638620c2c1c1077e2c320b8c171026e05044e241719fba27e20b6cd571625059e0008b0d022e2c2203ec07d162d05862198611005a33c45c541078866304431086111d16041c2768582829f04140d98034825b29ac58f8d11161d04360b6817114c9020e0b08ea880d301a4477900f017a05446d482ab0106043416a818d17a1047610883c4821b00dc745900f0bae13d4200840705aa11046bf410798220ff401f861a8177042407e405793e2015a041c037021a08d42e38f4e806b1f2441c81ad101100b62198c1717bd0036000802d001a00d405889ad02c6020c5d98ad48107000444f802f1c9a2bcc34286bf18b100d601a800d005a02641c7808301763aac0338bb313422b3c4d78a488107003405d802d0132041c0b1838f032a020c0b6811d0076059c084889f005e36f41e58ada823b2fac1ca838713de20fa083c9ab113e2bc205dc0b1001b026405b800d005a02ec000867f13d902ee016800d000227b44f5809913ce12440b880bb13c21a844e0819508622d5c4f18de50af627a403784b10bb620fc2cc8840817700044f68905007e2f1477283eb098607a4114403b8e5e1fe201ac67f005b0034000802d006a2bac4f69061016226b201ac02d001a00d401d823d15d2012c796889f0d0a2b943758b4703e22ab201dc00d005a00d4058802d20c2003401a89ab20c2125c0e38989029e1b9410b88a6806b27944f5849707c2071c4e085790db21bbc5a4902700ce054436d89e5038e270405e9061130600dc1f08497072a276401d8035088210fc08389e703ea403c1ce403b93d6276410b890c805b003401d89e50162003401d89e5159a01040008aeb007e2694084802d15ca3bfc34f86f90e023bb456c893d073e2b9c1ef842700bf15ec037402d80762694084804b001a27945668ae900022bac4a8803f0af22b9c0168a250af62ab403a806e805b15e40f88ad90796269455686b70ada00b4437816d149900ee01d80b100bd025e5dc8d8680bf00ec24b805f1342042404b8acf079e34bc0ed81431139025e0008ad513422b4c24b81f11552025c5688387047e08ac259885e812f00042bc8ad480bf125c01f800100be2bf44d58109012e2bc40b883cf085639940ed8adf14a624f40a5811c812f26ac084800115fa25940208497007e135c07e8a53017a2a440a78dc9025a061202fc497007e000404b805f135a2bcc0848171079e34bc2158b011cca076c0a183f515c2295405d806680bf025c2bc805f108e019c0e8810903f907463078143134e07448508efc83fb211c0338143092e34bc07e8375149d017e01f811d00be074208ec04116b623bc1cf881b0b86325460785a30942053c0e781f50fe5017e0258497023a017c3ac411d95de2ac46ce8adc812f010424b8001023a26b408480fd012e295208ec11d03e3211c373411d8082135c2bc8497023a04244d48b5b073e170c2bd8ef70c5601bc30385db11d504762bc849703fa38fc0ff81f1023907fe26b8041007e2d6c477839f09c2170c2bd8ef7192a303c315806f0ace13cc1d784790cb507c60258579092e07c407e81ff00bf017c2e841ff8ada291208ec56d134626240b68137023907f624b804109ae2d6c1cf85c30af601bc31586070ff907c656e856d079614aa0f6c55709d507464d38117134500ee01f800d000227844f681a303a2279c08b89e3007607a20e8c03f120a2f1477285c307d230341e284d70af61bf4432806f1c9618ac1d489e8823b34b46c940ed8c0e176c46b85570aa900860228020817f125c00089fd130a05c41e78d2f08562c0408481db028639941fa89c513e627dc05dc09d03e5017e2598b430cda1a12006c00d01762ba405f8ad300be2b7c6c68ad715e1017e00680bf15a602ec57484c100022bf4745805f01322bc40608d1114a502fe00682270177))) (q (q (ReplayFast.packedGroup 6 0x42c244842b00060df408686db1556082c7328105113504360018a4b041639940ad8e9880e7000c01f810d12c22b9c03988de821b15ec085c06f1c9602ea02ac003007e02d43a389a311e601cc4d2842b091220745ab81491d2a019a01cc06900aa01a40808039000602d401f8959134e2bbc0048aaf0af6011c2168c5d098601bc1cf85db07d63a3c572405384223b5201cc10b091210ac034857b1c9623bc080803f00de0434025802b08421ec403380bb14a20c240228ed707d20fc402983a10072073a086c57b00de000c01f810b00d202d40808ed707be24e4389871d20161a644c48ddd0296266a085c0690af6392c03780bb17662b9a080c57901f90156277805481fb03f403480030af602d422389e900de21942ed8101047e173442c8ecb10ad04062168c5d11ae135422540fd93ca03165d98068812b317c2d98ab080e7373c60f801080d301a4569806900e6003404a80030af603f406289a081fb19fc56640c5818a1a545a4800300de046c32f40c584fa04ac0159055149102562bc806915a602540398069001a2b3c56880c51342012c015800915522b34565842b09121084105881d149204143b240c5959e2b442bd8003018a03b603780bb891e31aa04ac07300d202542bc8ad115a600344d08003009600ac004803f159e2b342108aa908561224524881d0292042a04ac06915a615e403980690af6000c05a89a1128a2b3c568806f0012025424785db1552096c27e88c6812b000c4d08acf15a2012c5e780090d1e2aa4594817f19ae2922039c9e100d301cc03480ed000602545b68a530c7a34a457440958006017433f810107ee2ab2039c06901da03f4017806d000601cc56f80bb15e20f2c22388ad012a2aca039c05d00e62aac55788931f3a3bb45238aac80e7043403986f30dfe321c56c8eed15c9043603986f3169e15e452140fd80d203b407e810d156630e42bc8af6821b03f4017838900ba2abc0868aad07c2321c6d3848908561ba438c854109b1043602e80990af227bc16c86e90d42290207ec003007e01b407e896515e20f3c04a871f027605145298cf3158903f600180fd020301cc3798b4f190e15e457340fd805e15e407e869d18be1bac5e7827d04b6223a07ec0730de62d3c57789611c6a05fc5284073805e012c34c868d179e09f403981d304b6161a076c57901da01a401789db07361bcc346804b13b22d0c4f440ed93d615e403480ed13d2279407e825b0af601bc27e849518d503f64f4802f0af621944e140ed93d21d145a786e916523b8471a876280d3003403489aa80d7164464d406980d201ac0068fb6818b057400a4069801a01a44d540bf828a1d9a034c00d00d601a400185370a5a26941f08033017e2e6c3be86f30e521982034c033134e01a44d18861134a1a842bd8585131201bc214833e80d3000c4d383a500d226941f08489085600fc019859b0e322624307818080d3269c0e9800301321a842bd8579131201bc4d48177091e176c021815d002a01a205fc2010f5102ee56f8ae910c22bc2035c00d130501a60ce8848801b02d4001c00300020034544405399063b5a006c575000601a4001800d017e014c540857b01762d6a020c53700820b141338bf503a631045f582850c0204841e0833717da081c18f86550986135463e806b05360f541eb83dc817f068c2ba800300d2000c0068053178a2a04280857b150a02ee2cc8a8701da01ba029c00314fa15d4029800300d315e4542405380d216140298537000602ec4c781fb14d902ee1338c4117d6048442383c080d3068c029c0b1000601a405f80fd018a2a146f283e1001a000c4e38a6d006612dc4b8805301763ffc17040fd80062a1a062c0690a6e02fc1f08003138e2a1464485770dde01bc5a484950c0e046c22c8a3d028a398403340bf801a000c54040698132000c0068a8107c2271c5438033173612c43798699017602fc536897105c20c14034893b00a502fe01986db0f1502ee3be896f00cd014e00183b8809f181c2a1400d8002000c0068a88807b058c01e853501621f9a006c67f1766003201cc4a510290036027806d001a000c04c8163071e28f401c803b0d9100e600180391509013e01c800d000602640b1838f016228f44ca89970f1e00ec4c84039801a000c04c8039071e153c0258a7d15062a1c5c9825e8073003400180b1131d003600080031512068c5d9800c802310e41e2400d8aea15e433f800314fa00443508099032a000c5438a85150612c408c82d90dd21bd43a98a7f0b0a10d400640118d42000c51e809913aa272c4e984b10a6e16142968435032a274408c800d0f1e2732006c037201e014c41f81f503a6070a001c001001a00e40c6812902da04b4001801114aa013c24b80bb08ee09d41d3800111f623f40808126809f0004575401188ee03140274003807206340b6812d001a04a405f80fd0022000401f81170006056414789b681fb000453182e3131502fe00089c5130a03f44fc4011800205c408680bf02ae34bc4c589b904ae1c84008416d816204b4094800d031a00e40008183030a08e40b641858002242c48482fc83073b941ef839500020efc0e081d11b1a0614532412d976604a60c68039030604b40948001033626d458580fd8212125c07e41838162060a0cdc00114aa071c57541838072) (ReplayFast.packedGroup 6 0x4ae0008811141e019c3be813f0606207c2578c5d142d0306000812b00de04bc0608581143d03060008eb700ce02c44df80b5141204fc06080010a0228742ad8a1907f2139413f8a170afe04b2097c0b5000228745018a09032a124455f412d94421df440f412b8002287431c864b0ab6123c095900f016a090c0608001141228740ca8a0302de212a095c001143a18e4325855b143204ac5eb8a03025a02d4504412d800228741fc816f1076090c421412b8002287450c83f90c72192c2ad88831ac22302094c001134a02b450d4117822e0f12093c65d119504860a3885a823f0eac6c341198a5217a208bc32b021611fa086c59f087a042c1a7847e821710f42fc83c482032d842588fd2810f01140438e6881fb0c1c0fb40c58062031206ac1450a19031613084b3056a024a05fc1df16961b8a04dc08507121b346434099892e309204ac2af008a0c1c6038f6d04ca133426a84c30f0a19542d48c832081024626980430246018417440419dea3bc402385370f823104020860111de0e7c1ea81f6810f0fa41cf405b84c2266a027cc510776013a02ac60709323202025c14108d900e6471886c801b16f445a400993d62d3c4f440038af227ba000c00d000200e404d800900aa11dc02d804b0056000c57c8ab50b421a143418c5f0dea02fc8368b6d15d6415452a405b8012015423b8045007200041d28ed703e61eec1d083e9097e129c203803f0a9a3ee202cc477008a3b5c1d083e91af214bc20b4055813600e4000804b001a2b54004857d0072000455a8c3915f1012e01c8003000202cc4f6400d801200e404c80d48013021c01c800115fa00e40018001018a00240068581013600ac02d812f00962bac037805514a9012e02d800900b200342c080030096057c60d405b801a0164004803f11de047a025c00d00b200fc227400d80b20024062809b1de216045d98ed707be00e40008af3156a01bc57585b3169624e2004c0c5001a016401c80030002024404d800920da2db457c802b0096000401c896712d62b845758a55079604ec82a8d23012a1542004c09b00b2003406280910072000457c803f11de00e402d80088137003404d40918072000404d809115f200ac01c8003000200245708af301fa02fc10580bd0dee041462f877304f9002601c800100122ad204dc039000226b2048c039082d016602c80878166000a02cc0c500720004048805915aa181401c800300020404043809a8203000401c8afd000200e4001805d007e25b40808aeb156a02f46d38c550ef9026e58a8b1b0532042a02cc0c5001a026c02c80010072000c31e8af3017e291c07e4059800200e457e8003007e2c74000803911de00fc02c8af30006057444b80390006000455a817f097a2954448806680b3000c0008039007e26b458e803900022bcc01c8003000225b457c817b169e05fc374805914a902fe01c800115c21d4c57940918136024401c800115f9021e0018033071200e4000808715c22bac1e583e11912218437486ef15e62d245b68a55027610bc3d48df708ad02460628091000600e400080bf16da040652d8aea817f03140488003016a000c02e8039000226b45758ab5190e0f846d380bf04b61df41578e78812304040488c110d02351a048c003016a00fc01c80010122160402e8e2b039a2ad2085c72702761e02080c0010072000c790810115ae2b82080c00100722bcc07ec03900022b843c78a54812300e400180011c560f7c70e877d007e25b40bd82af163a0242062c03902cd02fe01c80010dde2d2454e806e813700e40a7409183a6010c0ad82651eda037c1a4851512460bbc1a140398aea000c059803880d310bc09e8fa6807301a401c8579013615b42bd89eb017e00ac0488a671642031458c813b085e125463d9054812301a401c80030af2026c2bd8e4b0af601bc2ed8091118e125457440bf800602d42bc89ab013700e42b680c501fa026c015857b017e040403740bf807201a42b680c5017e03f404d857b001200fc037845312a2293456c8aad089214dc26b831d0b5231f42568c0709c6019c09c8550817f031403480390ada15ec725803f01fa026c02f802b017e0406528805515cd02fe47780090bb6231c24a84d7142a2ab204dc0fd0072000c034857b1c9603142b680b500de26a44c489a50bb604ec303849504b9024601f84331796176c04888c7083a17bc45b4091807e10cc5e585db0fda07142f78c5880e716447ed40558276181c450403980722bc42bc8055007201a400180730122026c7718af70056000c56f8eed04161bdc37f810518be1c5434686a30b42339c770803f15d22acc13c816b09123d744a38bcf0c46023204dcadf0f1e294a048c03913d501ce0348055007227ac5d9802b00962ba4039842114a501ce5d98ae9012200ac023839f07be02fc0be40558072000c05a89aa807315e401c810100d20154001800112ae254c56d8aef079602d44d3802b17662b940398a4f027641542a88be1012b351434784e702e605d41168b290d4a0a043f8407380122abc5d98ae5008e2564001803f029202f477a81d30db633a469e840b0efa2b0404d87f70d22051430786ac80ab00e4080806900aa012c015807308561224210881d00ce042c56e8a511dda1b6c04a86f682171224215881d00ce00ac02584210012)) (q (ReplayFast.packedGroup 6 0xb2c16482bb051a13ec206858f0bc603d20f3cc4d067a33ba0f2c0af0416260c79d898f13120014716816503ba26842348dcd08c6189c0f381e51606389433188a3020a01bc2498f4883cf00a44d341e5931e3cec4c48029134e124439189a283bb3b5c002c1dd07be00a404889a7135626b429483cd03ca04a40e0820b130607f41058983010a00a44d38d77000a05f20f2c3df012226ac0ee89ad0a5200a44d383ed13420e241058983007e23cc5cd86e91e96262433a801083bb0f7c0ee81ff03ca0fb44c781ef03cd00b60f7802d134907960ee81ef07be07920f3c02903cd07be04889ab04b609845ee81c083cf269c0f389a4824b0d8c0928196805300a40eec20b130500a6000898f044200a40e0877d1cf6262401f8353134a10bc130899b0416015c78c89a0812f0fd46a78e5100923a7a016c141195100a60168581005a00044c78579044201bc4d6852903ba04a40a08607012e2ed41ef8029073e084a0eec02d044207740478ddd04263bc44cd41dd844214a434b87390a8e410c3028f4300cd0316303866718a100b6062857b0002263c0168ebd0d2a2d240ee822113521c444d08001131e125c1e480451cf607ba016c02d134907be4c48dbb073d077600081dc805b000410580b7018a0474062852d0a6615ec2198091007e11bc23f802d0422059410340c5935226b4110807f13422ecc000898f044204a424b81ef135a08844d48001131e04a40a080c5133601fc4d0820b00ad088604889aa823b39b48278e430bea159408e875e843f0afc16582cf05b617aa10dcd431515083e244850c83fb05040fe42019e7e024a0f2ce1d1341077610580b6812307040fe81c10416260c10789a7092202444d0853103ca269400889890e46268c03281dd007e23cc2be89a91a3612bc25a81231335079610589830122268429883c508523c62048c1e50416260c479803f038202444cd8031041e269c298814104021e24648817c8403082c4c18141041e070410089a3134e1a9c4c4420f833e14c41e28429007e23cc10589830b5614bc54889a505c2363c04389a0841702ac0e0419b9716351a0c6ca7d0e3e271a0b8c22b14d905a61158aaa8143000410581690142053c107817e82d300040d440a1841602840ab819b031a0bf2050c121088e0004807857f07fa100c1078171092e14c40508221070605cc0b4838d0359083e80783fd0a023a2c5bb88ef08aa2f12105c12102f6000405fd0010301000605780bf02de0004090817b041634a45b681a2800302fc1058447015e07140b78b6d034600041078217885e04ec4b8818500661ea41cc8dff0efa1bbc24a8b4900de267c22b40bf815e083c05a80bf03fe02bc2be820b033a03a40c2823f09d102fe10d820b015e15b405f813b034502fe10d856d043e15e405a820b015e07040d1857b0056067403784950bb602fc0338e4b042d086e10d821f815e071210dc0af02ee086c5b685290056082c057821f11de00fc5dd81a300ce04ec82a86951692046c03784e10b02067406280fd0309087e1058085015e068c0ac842f1b6a12e40ce87130b020c4210dc0b503fd085e0ad882a842700cc01589a0842310cc5e58c5907a6360a107c0b302f5082e057863d0385081e14888cc840b01bc0bb863902cd06fe2448e00820714c418d847d060e06fc0814201a07615d482781ff0786339458184bf098e2d4c25384f916ee1d7c1648789032d07fe05781c083fb02bc4c741a9824202da0aac4331f7505363f288a5035220da090c54f038602cc0c082750afe020e03783830cde12644524025888e022c090400b801607fc0fe8529029a05bc24b808300ce00942f9414d801607fc0fe8083088e019c0a180010299002e0aa80b10382002c0ff81fd02de36640d141558162070400581ff03fa06140aa816f00ce07b60a184970e75002e041818503fe07f4294853d00ce183c00581671c2a1c6c39c8543095e2d6a005cef1033a06e401f84470ab6135c0f6800b02b213dc24b84e511d107fe059818083fb070c0fe8c05030907f60fe81c3176605ba0fec1c3071214a45a386e91f0e18643028abb03463d2c605816683f7020c03341f1805e125c0e841e98b7e112a0edcecb1dee351a0e8cc8707c20424379870d0d1a0fd479680490761073e0c08cc902cd07363be8ded0345030e0618f4c812f025c7ef400180021d5a0e3c001111907160008a208387000450d41c18002261a0dcc001121d06b60008a0483470004501419d8002287a0cdc001122106560008a34831b000448941858002283a0c1c001142106060008a0882ff0004505417b800226fa0bbc001144505d60008a2882e700045134171800228ca0b7c001142d05b60008a3682cf000450e4161800228e20afc001145d05660008a1882af0004516414f800228320a5c001147505260008a30828f0004503413d8002284a097c001122d04ae0008914820f135438340999b8a1a545f48098818304a40568001121e00fc2ad80c1025604bc50f813d020e285a09ec617178a3b941f2810d0991041e00080b5141202c44df812f143e15f4510843300de0f14293803304c6019c000890f05ca05941f38c11020e0582097c00100de10cc05a8a09121e14042c181b91a8e3bdc0f0412b800202d450480b1137e15fc2c08a21143e04ac096c6211e85) (ReplayFast.packedGroup 6 0x1fbc54240298156002a011c0230cfe2a0c012c0af0015008e0058023015e2a5a011c00115010036056800b801615f4005800d004615d40144023816a008a006c00d0385008e006802d001604840bd80bf03850036005800d0aea111c060400d801615fc2ba800d074a02440bb8025006210143dc8023013500c60058575012204840bd8177004a057400683a5005a00142bf8bff08ca3ef476d86c10dee3cf404d402d833a05bc005857f1c9601142ba800d074a0e84744800b0aea05dc006800b0afe13942e988d2801b0034005857d033900960d4800a801b00342ba800a801b05dc280800b024205ec29e855b001a00ec0128033005a0284772905d077e0f7c09e814f006205b2019c55b001604bc09581950252021c0f9806d0b3e16740488510804b0034019812900da009201bcf2b04563e22019c0330ab61404005853d005a028401b872a806700ec006855b001604840bd8195029e055c0a080a107c200cc6c4816c8077003405a80258ab600a40e1400d801a008e0ae80010016059c2bf8501002b0054076400d801604840ac90790016156c28080c70009002e00681c31766008c012816f00b605ec0598163016206740e28181000a002c0178177007a00ec0b38c8f02b1016e011800d00b606742bc80c080b7022c011819d016e00040b385790b0203d4102845c8083033c0648462804b00340e14023801a070c011814b02de008c0c081c5016605ec0008005169e1bcc34c8167004a01bc388827d04b63a4c0d0402582ba140432580150175008e006816f004605ec0e181c51f52068c21c86a1039a01fc0bb402382de008c0cf8501001a070c0e28167071e02c40d1800502122d3c37786f317d21a346148077026a0894115806703aa0612011c19f0a020034011804102f600940e14041838a019c3be813f06ad0096012803d02ed008e01f800d06a6070a006c02302de071402d8005001a05ec059818103da07ea011c00d02f602c4006817b01660604006817b06a2001408484970052008c0e2800d02f6019c04a868500ee08ac0208184812b1c5445f85ce80b700340b04023801a05ec0ce8579016200a2006c00d02de016c00681c501aa008c00280950659008e05a817f0046051a06ac05b001a071404a80d51b4e05fa06ac0d5016a016c00681c5012a001410980e907c205241bc817281d303a40a28e1d02e503a604986930d2a2d745a48c871926052206ac0010086016c00681c5012a056c60382af1d8e3db413280df0a4203546d381ac81ab04ec406880f0832104420a87bf0f22043c10940958efa06840b781811d8e0f8410b81a2801b071407e800500560ef400081670856122406a806702b6003404a81a0801b01141cf80fd000a00a41de802b0002059c244842b01aa019c074804507be1e440d183a1033a111c2bd806f1c96003421240e9837200fc0228ef11dae0e8432381a101d103f60a5805b81fa40040a0819f007e07140dc816f030a06846ee86951692016c7728bc507be0fa426e81af039d03f624b80fc835f10a430640fda00205040458447038a05bc07e80050052015c015858500ce10a406a40fd837200fc7728bc507d212bc07e81ea834309840c2407d8a3a145c687403580fa068401a81af03621f12018c0310185030603680c102ed06fe0b58d52830709840158da31bb905d62318f5508d10586058817a82bf16d42f3414b816a06020a4c17f0002057a04dc16111ce052a044c02b1e7a32b410440298112026c014816681eb01bc2c0819c813f39541b8409d8282026204dc177079a10ac235802d0a5202240bd80050056021401f809b091211cc06a815900ce027c778818504c23b5c04e80e987be1e440d1409f833a158c4088184805b0014044817b0056071407a80e9029205bc016813b013e068a04dc09b02dd05260028177038a03d4215857f038201bc135815881d306fc07a8005011205ec0c180e9029200ac0ba8145005903a6044817b037e060c0ba80f5038a03a455887ab0afe052a0e0c1bf01ea11ac20b4183830615fc0e2418380de03d4044817b000a07040ee81830456077c0b98f2b096a16920efc0f502ee06fc31c846b0bb6392c3dc88d883bb122c215802b0f6107060df80f5038a02240bd8005040600ac298826903a6345c0b780670e5a1c5c65c87a6837f15f40e241a59cb2001207ac167012300a4044c12102ee002c0e2405b81161a2a014c001016d00160e0820b1306022409480910442001402d81dd1342084c01480930d2a2d2407a8f03133903d611081dd034a2682002c005180e12bc04881dd1a36268202bc05702b60252048c08903fa04a2016c42b037d001600281dd134100161058983011200144d2808501ea00cc016809103fa024a048c38900521a3c7cd89a6805b00cc07a8089134a00a404889bb158a05141004005812226ac0028091041600b44d089ad05163bd45df8ca318a6004c1cf402d8112077c1058983011202bc016898e83bf0e54014820b025226f44d8898508560514109820e811302bc04440f581221df44d5408981ea07940ee8029134e00140449077131102264c78431011226841c480910416260c4d58067135a084c0998529079a33d40ef40f583ca00a4048820b0a6e0a2c2c286a1177e10d421b80af0af615e40fc8ce11946233c4c7866f0ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x29f401489e1028200340028dc50d2a2fa461a8071169201bc337811b1ffe292202fcad500be01d40908aca80eb00a44f0802514fa00340d2405f95aa01c401489e1004a29f400680051b8a1a545a486930d0e1a5c39c814115a201d45658d2115520354062805e80eb019456a802913c2009453e800d000a02740b5814a80e300a44f0802514fa00340028e59013a2b2c0b5806500e2052c56a407195a615f42ad802514fa00a44f0800d000a02740b58e59159604a45698dc50d261a1c5688c2b0afe3a340a4808304562d4c4a08aa880b300a44f0868f004a29f46e28044808f067c17089e5026e2702022c00d00090086014804700fe01140388021001a00144f489e313ce042424882a507be01644f68c33098a276202cc045008e279c03f89e300420034002805100e227a43a886fb0e4a0bfc4e086ff0d1a124408482a507be241401f8ce51a42276469e87eb0f9e041a023c00d000a011403f802913c601c44f4804713da3cf437f80511206241447f803f00423394257810918662764269810d13d603a463e8529184618dc1aa843b00b20834241811508fe08b40b589c107ea071c05c80ee808f00a4010800d000a01140848ce5007e241415b89eb00fe278c028807113d2135c2bd806f00ea27640238d3680ff01c40058ce5029201c4010819f001a128427c909f008a00a400281090fd62ecc24b89e480af003403f4045808a01c4010800d000a339401f8ed707be0fa41f6808700ca23bc6d5809900ae1adc64a80b308aa03aa02bc00d00423b5c1f68ce509a6015c3498701010e04f41fa80651b560f7c01f80050112204c4988ae4811300340108ed707da339426980570d261c04043813d07ea0f7c0028109092e108a043ced707da33940228021001a00140158071010e3b5c1f683e907be00fc0228071004200340028add12922b640b481f709ae02aa043c08709a634d402b4087800a396435b404580420034002802b0f3e0034672811d01362ecc04c8045007e008400289510212022456c839f010e04f43e583e90a5e07d2044c951007e022418b82b715c904765d98021001a0014015816d023a1a1462f8dc3155a3774574416d9766008400680051d4a015e002802b0116370c574805704f90266010800d000a01c46728bb315ce050472c809915ba05ac03281490c6a02a20b3c43308090476010800d18560012005c11d0015058e0f3800a82c309c4005415d83ae002a091c1230015056e410800a82b333bc00541579ed2002a0aac44d0015045608a800a829f078c005414b98a6002a031c0630015038e071800a8293413c0054147a066002a0a1cd51001504f6721800a825f0624005412b8652002a094c75f001504965e4800a824339f4005411f9d66002a03cc07900150466604800a815302a400540a5814a002a030c0610015045e141800a82230a2c005410f850e002a07fc18b001503f60c8800a815f063c00540a38146002a053c0a700150196032800a815702cc72c8ada80e31a6c005802919ca131c010800d000a01c45d980ab13d62ba457e802b1b8639f43498dc115bd02ae5d98071005233947788021095e15e402acab513da2bac130814100a901c60148ce5098e3bc425780711766023e4f28ae9090e2ab2038c64b19ca00840068005095e1264038802b1b861a5c39c8c4f1dce002c67284c700420034002802b1b861a545a48141088e02cc22c8db915e2237473d8a5280e3002c010802919ca131c25789eb189e1cdc5a4902f13823b5c1ef811f127204c403c89e68043002c057802080b3376479e40218016003400280210156271a010c00b19ca12bc01f80af124a0084542808f00b22a1c04a82311512249401f802b14fe01443848b370efa09cc0384059924a00fc67284d300b203fa047c00b015e023c2ba8a86811f002c0578021124a00fc0158ce5095e023c5418095008e130c1d1839f15020f7c2158489103a03f4033876d05c1025653680950305023e00580af00422a14672857b16a201bc2ed88c7092a044454040218016249401f8ce51de2131c5368a871bba1a3c37a808f151239f453f8eed150616e4010408f99ca131c5438ef114da377434b873904c212bc76c40899cb202245754071805608945408a8914fe3cf402886f70dfe317c346808d011e01c4098814504b604143ba40ff94f62a2207eca8102fa2a0a07acc57001503b63c38af681d327b44f189eb023227a206acebb0015033e4f280670286271a063c2d3059a065a061cc4d0015030600580a701fe11ec0928258817f002c0538eb08177126c0dd40b78866045a05ac34d001502ce01580c28163002c15f82cb030e018a056c49b091e2a5a050c24f1d39026e26984c7047d02560b88a84812740fc0054091831a2a0203fc1090009016e79a800a807b008c014802d8002271c01e803f0a5a14e4219802d0b02045c108813107ea0034002802f0a4e000404986970d1e1ce437a81550c0a151c5518aa51c3a37cc54a8353210a0e0c41285b5108900f6005803f086600b42c08117043e2f2c000825b06a6081c2db840907de01941d98d470a32132c1c9402d805a00fc1a9403b801610cc03280610146160c5ef84810c8206640cd403993fe00e2016c001005900c60e980431ea200c2019c2d716d2351a018c52315f500b654489c7150e) (ReplayFast.packedGroup 6 0x138c032874b1512003c01489c7010a0e540048a3d002a111c09d8090802b28f45438529001e0e24540858100de00545418431079a18e44134015801e11ac01e4009804604f4182815100a637b2003c0250052003c2808007001200dc00a802b05c2012c54384b11d8e0252025c0250012001c00a82e1005200ac0988df9014e1d6a00ac0370012001c0988501004a012c51e813900ce01345438eb90afe0054541404d800e002401b8025009628f409c80670262003c280802300ca00fc2588711012a096c157804315f6055c0e980df0a2a0ed2025c0370012003c28080250d8a2a1c2588711042a025201bc04b000e002409f80670212140401b83df1c5a016201bc04b000e002409f8067001e00dc09981090262008c477803f1c3a2e6c12d86ef0de61c0c3468427185601bc1128eb71c5a29143b785b08097001c004813f00ce003c01b81410052011c7638aac8013003c01280290046271c00481f113c900260128029138e04242808059004a00a44e3800913ce12440038131004623bc01f804b1c5a16c40128029138e0424011806503b203243f5404b826200a401188ef007e019c62d804a8013009401489c7000e04c460880090c42019c02d804a8013009401489c70a0201c2003c00f0a0200a402a800700ba00243778be9009a279402789e700be01c60ed81e100dd017e0148007009a279402a800f00ba27ac28080090dde2fa402789e7086601b408486f30d1a01dc2e682250de21ce402f857b13d9017e0218101169a181412d80dd17e5013e0148c290ec6309a026c0550212003c01480070a02017400486f30d1a01dc1168f2d0dde2d245f486f10e7227ac25888ff1206125c39d804f186a01340db405d80aa0424280857f00b301bc2ed8058800f0154084800f0a0234746f78d1b0d261a1c615850900b2001c2bf80ec800f003c02a8d1b1bde1a4c3438c2b1e5a001c11284af0e1e0f7c68e9001004623bc017803f00ba2ba4021812f14a6305458382b115e2350c358852c80bb003c68d84af004623bc032803f02450166037849b118e2d543f54055804a00a401188ef001e0e5401f89c7012234747858a87020629b2025c135027e2702001c02300ca1d2c0078003009501464f7804b86b22aca024c00f15122bf455a84b700a900ae0678067028a04fc540402380460094014800f005e00ac4f289e31df2271a015c02b08d6003c011802500520124800810915b238c43428c5f1c8a37bc5268fff025501260078395150202440988079009500ae0118025001e00ac0248a811f3a2a0a024c00f005e40046478ae48057008c012800f15b229fc1f080aa804700a400780230056278c084805115be0174555804300922b6c2488f4914962f5c0088d4d017a028c0504049805600a44f1800f0046014456f805d1556010c219805b1f7a292c34281331e5a30ac3878d1b009208941ef84af18b23054065876080a3042400786c50afe292c03781331c8a126c38786951e920f7c5f48adb0176064a015c023001e014462386eb18be003c011802f005601647228def1c5e2e6c16c8131027e096c1ef84af00ce25cc7c18a5300ba291202cc02300561bac028800f005200bc01f8905138201644f3852d188a04243448be900be3ae41448a5d00ce01bc09a80ba80bf003c028802f004600a4622868917d21a0c37a81090a5a27ac5a3839913b20f7c02182e518b2019c09880bb00de15ec4f680971ca206fc6e8405995fe003a015c00f005200bc02d802b191e279a015cbd7014e317c0078def1c5e04fc12d8fe900cd008e0128029001e00bc53f89c700a2008c54183c7005628f43628a8707f23bb402e8cc50dee29b41ef8c5f1e7209f2015c02500a2008c54183c708623f2c0078029004a271c042838918be1bac3698def1c5e2e6c16c813904b60f7c257853f00ce25cc5434023805200944e38447001e11ac2198fbd004600f437b8a890afe39441fa80b6801f00840068059005227841098005004a29f4569802b1596003c566803f04120c5c3428acf18be0d4c13e405980b22b3c0158acb0052009400689e114fa0c5c0024059801e16ac566402b801e2b3402c8acf001a00a400289e10056009453e805f0d8a01c202fc02514fa00a44f0800d000a00ac02c8acf00be01c640b8a4880bf2b4c0128a7d001e2b3401489e1001a00140158059159e2f5c0b5849102120a8c79d806680b301940078acd0a5a10cc02c812917be08bc2b78125021619140078acd0866251401f805f14d2351a02fc00f159a10cc4a2803f151501660008a7d001e2b340068005021210cc0328945007e05ac07f8a49005227840158133011a1a545f481b7036a126c1b6806f025a019c26b8afb061e016422f821a80b310cc2968d4701ba0c4c06680db048e009a007c0590052009400689e114fa00146e286970d2a1ce45a4807100be14a403f8ad110220dbc554806700ea2b3c7a6800f07be3ce4524407580be0034002807f15a200a44f0802514fa371434b873900e20dbc34a8be90d261a1c0158141128624fc61a809d185601d41a58c45045a192c04f407f805227840128a7d001a001403f8e59159501fe038805f0a5200a44f0802514fa00340028dc50d2a2d2402c86d7027a01fc567848d1c2a0f34007806702b629245d48151017d01fe2c08075804a)) (q (ReplayFast.packedGroup 6 0x94c19d80350011012e32580250076009a017c2bb021e4144054801b002600ba01dc2a905e605e401d8b2f0bca12140b085ac8087074c132811e8083017c3dc403f80220114011800902421264573402f8596336401780e4804f00fc4548027115500fe01f88c90cae236a01fc651024d00f61b9810b0c8900ee179838480731eb41594031892a0044056402d85820b341c240278c9e229200cc03b022900460088165008a00640078059002204c40128383002b19bc033802900de001c011810901761acc62f8def002a27a44f381210f7201ec4f64019808a003c02c8011026200b401480270046001c032858113d237bc68d86930d2a12bc027868717d2054c021807714a208946148c1515de032c00c8030804f015c02c4011807e2bec0088025008a01041f383ef007200f402181d314ae009c05480c701f100e60088043007e2bec0e98045014a00e2020c011008600fc57d81d3004a01140208039804e2ea403140118022003c0108045005a013401c846508d210e41ef8e1d00960024003813314a100e60268011001e00a4302803911da189c088858502c638847124039808a014c0168277007238bc34b87390a9603b4427404d805200fc0108025005a01340288c5908ce118c23484350872016c030806902ea16a413b80390b6a044a034c06d00fa01a2036c4ed029101a6026805108c6059c31d4061808a00b416080550b2d014601f807111de19dc0a4404d8b0215e401f8025008a014457d87b900c201a433a83ef01ae0f14712845b01e201740264069808a00fc57d8463086a07d4031c13d004501865d1834108d1016e16782d1057a0b2408b80b48023020c012804500520024084800f0042018c3f58819002201a4030806d03a6010c02d8f6c80db011401689db08e20e1c029885280d3011401480090106018c2bc85810f72232c4f689e70c7201ba031c49b092201bc2c08045000e27ea030c045000e178202fc36b0d9e0462020c01b00260184175882d01c1004683b8bd70146004421c803f004a01140288041095616c2028c2d3058220b2027c051001d00b60168070809b1ed4037402d8afe15d40a4813d0afa3a3401285ab08fa01340278435070607d4016405b81e2020202cc009008900b6022802d001100ee21f80ff08de160416d836518760492019c2b905860e12017c2f9105900b6016814d0f8e06ac3f5402d820a05340d981a71079007e28d821905ee016200ac045003e051c00f8015049a2a4200ac01f01c610fc07f8bcd0616018c23e801505ea0be403c80d10152004c15e8129004215b41e28c130126092427f8e4117e600e4035852500d9005600f830b002a09245484015803e03fc054801301c610fc5e68063002a04a405e80931716039417682ad0072044a00fc045003e00140108001139e272451e89cb00d2182c19789d70afe275200fc4330a5a2f2c017852d0a62007c022803b0212351c2ab805b0a5a00cc0168433008200f603280228067074c1238039007900b66a385570fc21f74207841b0fbe1f8c2da802d006618b202dc30f03f22f7a01ec0010f9a21dc43a8075105a106c17c8878807714b40108447000211ac4e585310079007e02d84330a5a2f2c01d801f00c20afc16382cb059e100c1ff80fb02aa17ac086856f06d2092c2db8325004e187406d8d468077016c2198bcb0a5a374401d805f1a8e304406d8675014615a202fc43308fe01fc0e5403b80b6017c01d4083807e2bea03fc52d086611fc2fc85850c3e0caa01dc63b0a5a10cc5e5802f807e19d2016c02d20a22cd46a3402d8b02057c45d8d46803f016c219852d0a6e16ac00f8bcb008a0bec0168581007601fc07a80a9005e09dc1238433179614b433a8d470c3a1ac4021877e80ff001c483402d8a5a14dc2d584331796081c204806502c2160c2e5803f09e1007e02f805b08662f2c2968045003e0ae42d5853709ae19d46a38033005a18b42da8898806714b42198bcb057219d46a385ab006618742db83fd00fe00e413b811280ff010c1568380806710cc60985ab05722f2c17682f70bba177c2db803307ce38f401c827700d901d605780f71ba1017e02f807180460112036c471109d017e02d852d0a6e000402d804508661ebc41682f900ca010414e8bcb0a5a007c2d581d315f6091c01c80d31a8e350c358861d005a21fc440841b10f900b62d580210cde00b44f0401f808a000402d805f007e01c4036801f05de0dfc0de835f17bd01b621980dd05ce0a9c036407185e619ac036c1bd17bd007e000805b0a5a0e0c1c883010002016c00f805d0a5a0e0c0368043182a128c2c0803280db00041c8803904ee19d4089405f80020e0c3398c1080bb0bc4416405b800200144e3405980da090202ac06d0475014e036823e80670084019404f87860302026c5d702b9002e090800a802b0b1c058400d81860cc40ac4005801a001401489e5092e0052025c08b0e1e1b1a01bc2cb01fa2e2c5d6402f814e1ae40a1402b8012001c014800f0afa40044f440158012008c007802f03a100260128029001e0e544e3800900ce00542238145012100560118025000e2a140a484e300ca1d2c5448029138e0214540802b00b615f400a402b804a001c54280230b0201bc032874b151217645414009804a001c542857d004600940038a850292) (ReplayFast.packedGroup 4 0x1b045bc82c3024a004c00d85f100320d141a3801d00e60c54073401d8c4a154c2dd40198c96002c5bc82c90d8204942ea82cb05860aec00e811e802f0114029802300da1abc0a4400d802200bc007400b804a192c005802d03920e0c00682ef055200cc022804300a9002e0228023008a00343258065002e1ed400587b9024a00f200bc01f0291003601280450022009c00687b50c960084014804109ae387c00b803d06ca0b2c15d8161024a2964416801b0026007410e829504b2160c01b832b00321494204829f00d5005e0058022801b005c3258383004e003401a87b2801b192c1af803d02960074006402f955a2ba425b808e802f01140138017005d00d601a864f0cb2236201ac8d70ca6236a00bc64b165e0b9c1788007002e04240044017814e00d43fe87d50fb21fec079864d0fa2005c3ff403586ba029c32580351002194c40282dd05b500d632786590fae200c3ed801701e61f4a017c64b06ba009c01a8038804f192c022802519b200ec01382a905e60d6c02e90511f5e02a2013c64b005e00ec01386cf023237a201dc025005e192c01d836b004d00ee1798b2e805f0094325803b005e009c07e864b006b0b742c2864b007900be3258025008a00bc025803d0c96009401d80450a6e04442b681190296053c0fc801d05f2))) (q (q (ReplayFast.packedGroup 3 0x3202006c0110002002c3258575002607a42e0800c802f15d400040138022002c3258575089500360988fd102c50006022801f0022192c006801d001601cc00080230a2204f2006c011002e004c000800d0c96008400584df089616d4292801b003a192c01284ff0392009a00dc02500ca006c013c03101b1006e012801a801b004432580210016137c22585b50a4a007403982bf057a13fc203813c8003007c0098001022a00240088029001e012402380050e3e003200fc57d0031006e325801a803b0044005864b1299006e597835b01510066008800700562b9a009c00b0c9617c41b2836914b200442ea800b0c96) (ReplayFast.packedGroup 2 0x15cc006807b15d5000e008864b000200941c18045000611ac004812b002a003a001c011008a001400440018006301c000400d8016192c360812516f1000e00880030002002c32585bd060e18aa001c57d00320112000c00d0002005c0088029008a002c3028023000e00fc001812115622bdc57389e904c2)) (q (ReplayFast.packedGroup 1 0x1604008800715cd0006037864b0002000c337805880070044005864b000218c4022802b0022000c000864b001618c40128383008a008c00c8ae500ca) (ReplayFast.packedGroup 0 0x22003c02c800120020012000c001008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25981 : (runProg 6 (evenMask 217) (s25981,get4 s25981 0) p25981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h36 h38 h44 h72 h74 h85 h88 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5054,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,Z7036,Z931,Z931⟩,Z2211,(R u121 Z3150 121)⟩,⟨⟨(R u72 Z184 72),Z5461,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1170 u21 21) u24 24),(R (R Z7428 u24 24) u88 88),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,(R (R Z2430 u103 103) u112 112),Z3341⟩,⟨⟨(R u91 Z558 91),(R (R Z6054 u24 24) u88 88),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1475 85),(R (R Z7687 u24 24) u88 88),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2647,Z3661⟩,⟨⟨Z754,Z6690,Z754,Z754⟩,(R Z1654 u88 88),(R u120 (R u104 Z2902 104) 120),(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5156 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R (R Z7115 u24 24) u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2242 44),Z3200⟩,⟨⟨Z326,(R (R Z5708 u36 36) u100 100),Z326,Z326⟩,⟨Z1307,Z7483,Z1307,Z1307⟩,(R u121 Z2516 121),Z3386⟩,⟨⟨Z654,Z6296,Z654,Z654⟩,⟨Z1512,Z7850,Z1512,Z1512⟩,Z2688,Z3752⟩,⟨⟨Z778,(R (R Z6819 u24 24) u88 88),Z778,Z778⟩,(R (R Z1761 u100 100) u102 102),(R u121 Z2941 121),(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5274 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),Z7303,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u101 Z2320 101),Z3247⟩,⟨⟨(R u65 Z443 65),(R (R Z5767 u36 36) u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),(R (R Z7638 u24 24) u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2574,Z3512⟩,⟨⟨Z686,(R (R Z6454 u24 24) u88 88),Z686,Z686⟩,Z1539,Z2762,Z3822⟩,⟨⟨Z809,(R (R Z6920 u24 24) u88 88),Z809,Z809⟩,(R u101 Z1899 101),(R u121 Z2979 121),Z4910⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5400 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z7385,Z1114,Z1114⟩,(R (R Z2376 u102 102) u112 112),(R Z3285 u56 56)⟩,⟨⟨(R u74 Z507 74),(R Z5796 u112 112),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1401 27),(R (R Z7658 u24 24) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2593,Z3613⟩,⟨⟨(R u74 Z714 74),(R (R Z6480 u24 24) u88 88),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u91 Z1590 91),(R Z2827 u56 56),(R (R Z4084 u36 36) u100 100)⟩,⟨⟨Z896,(R (R Z6972 u24 24) u88 88),Z896,Z896⟩,(R u44 Z2128 44),(R Z3099 u108 108),(R Z4995 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5066 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,(R (R Z7070 u24 24) u88 88),Z935,Z935⟩,(R Z2220 u108 108),Z3173⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5491 u112 112),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1189 85),(R (R Z7432 u24 24) u88 88),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u44 Z2436 44),Z3355⟩,⟨⟨(R u44 Z583 44),Z6094,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1483,Z7739,Z1483,Z1483⟩,Z2662,Z3670⟩,⟨⟨Z764,(R (R Z6767 u24 24) u88 88),Z764,Z764⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2929 57),Z4460⟩⟩,⟨⟨⟨Z35,(R Z5172 u112 112),Z35,Z35⟩,⟨Z1004,Z7124,Z1004,Z1004⟩,Z2276,Z3204⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z5715 u36 36) u100 100),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1344,(R (R Z7502 u24 24) u88 88),Z1344,Z1344⟩,(R u121 Z2529 121),Z3443⟩,⟨⟨(R Z666 u69 69),Z6336,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1519,(R u37 Z2703 37),Z3757⟩,⟨⟨Z784,(R (R Z6825 u24 24) u88 88),Z784,Z784⟩,(R Z1787 u36 36),(R u121 Z2945 121),Z4612⟩⟩,⟨⟨⟨Z88,(R Z5295 u112 112),Z88,Z88⟩,⟨(R u85 Z1077 85),(R (R Z7333 u24 24) u88 88),(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2332,Z3262⟩,⟨⟨(R u74 Z489 74),(R (R (R Z5772 u36 36) u100 100) u112 112),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1387 91),(R (R Z7642 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2581,Z3568⟩,⟨⟨(R u74 Z698 74),(R (R Z6460 u24 24) u88 88),(R u74 Z698 74),(R u74 Z698 74)⟩,Z1552,(R Z2778 u38 38),Z3835⟩,⟨⟨(R u72 Z817 72),Z6935,(R u72 Z817 72),(R u72 Z817 72)⟩,(R u37 Z1970 37),Z2998,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5416,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1128 85),Z7395,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R (R Z2381 u102 102) u112 112),(R u120 Z3295 120)⟩,⟨⟨(R u74 Z511 74),(R Z5845 u112 112),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1422 91),(R (R Z7675 u24 24) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2606,Z3632⟩,⟨⟨Z721,(R (R Z6486 u24 24) u88 88),Z721,Z721⟩,(R u91 Z1597 91),(R u120 Z2837 120),(R (R Z4151 u36 36) u100 100)⟩,⟨⟨Z908,(R (R Z6978 u24 24) u88 88),Z908,Z908⟩,(R u74 Z2152 74),(R Z3103 u108 108),(R (R Z5013 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z954 27),Z7084,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2226 44),Z3181⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5606,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7442,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u44 Z2442 44),Z3373⟩,⟨⟨(R u74 Z603 74),Z6134,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1500,Z7785,Z1500,Z1500⟩,(R (R Z2673 u36 36) u56 56),Z3729⟩,⟨⟨Z770,Z6784,Z770,Z770⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2933 121),Z4512⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5190,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1013,Z7133,Z1013,Z1013⟩,(R u37 Z2291 37),Z3208⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z5735 u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u74 Z1353 74),(R (R Z7508 u24 24) u88 88),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2553,Z3469⟩,⟨⟨Z671,(R (R Z6354 u24 24) u88 88),Z671,Z671⟩,Z1528,(R u101 (R u85 Z2736 85) 101),Z3810⟩,⟨⟨Z793,Z6837,Z793,Z793⟩,(R (R Z1813 u100 100) u103 103),(R u57 Z2953 57),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5375 u36 36) u100 100) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7339 u24 24) u88 88),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R Z2350 u38 38),Z3268⟩,⟨⟨(R u74 Z497 74),(R (R Z5778 u36 36) u100 100),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1391 91),(R (R Z7648 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2585,Z3574⟩,⟨⟨(R u74 Z703 74),(R (R Z6472 u24 24) u88 88),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u27 Z1566 27),Z2784,Z3868⟩,⟨⟨(R u65 Z859 65),Z6941,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1974 37),(R u57 (R u27 Z3015 27) 57),(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5441,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1138,Z7401,Z1138,Z1138⟩,Z2392,Z3303⟩,⟨⟨(R u91 Z541 91),(R (R Z5982 u24 24) u88 88),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),(R (R Z7679 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2630,Z3639⟩,⟨⟨Z733,(R (R Z6490 u24 24) u88 88),Z733,Z733⟩,(R Z1628 u24 24),(R Z2858 u103 103),Z4188⟩,⟨⟨Z918,Z6988,Z918,Z918⟩,(R u74 Z2163 74),(R u121 Z3132 121),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5150 u36 36) u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R (R Z7109 u24 24) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2233 44),Z3192⟩,⟨⟨Z300,(R Z5625 u112 112),Z300,Z300⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7475,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2451,Z3380⟩,⟨⟨Z621,(R (R Z6246 u24 24) u88 88),Z621,Z621⟩,⟨Z1505,Z7837,Z1505,Z1505⟩,(R u120 Z2680 120),Z3746⟩,⟨⟨Z774,Z6790,Z774,Z774⟩,(R (R Z1734 u36 36) u38 38),(R u121 Z2937 121),(R (R Z4556 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5261 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z7163,Z1035,Z1035⟩,(R u101 Z2311 101),Z3219⟩,⟨⟨(R u1 Z417 1),(R (R Z5760 u36 36) u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1378 91),Z7559,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2568,Z3483⟩,⟨⟨Z679,(R (R Z6450 u24 24) u88 88),Z679,Z679⟩,Z1533,(R u101 (R u85 Z2745 85) 101),Z3816⟩,⟨⟨(R Z801 u8 8),Z6872,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1880 37),(R u121 Z2975 121),Z4728⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5380 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7347,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R Z2355 u38 38),Z3276⟩,⟨⟨(R u74 Z501 74),(R (R Z5787 u36 36) u100 100),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1396 27),(R (R Z7654 u24 24) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2589,Z3589⟩,⟨⟨Z707,(R (R Z6476 u24 24) u88 88),Z707,Z707⟩,(R u91 Z1580 91),(R Z2804 u102 102),Z3881⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6947 u24 24) u88 88),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u121 Z2106 121),(R u121 (R u91 Z3041 91) 121),(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5451,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z7408,Z1148,Z1148⟩,Z2420,Z3317⟩,⟨⟨(R u91 Z550 91),Z6008,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R (R Z7683 u24 24) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2642,Z3645⟩,⟨⟨Z747,Z6666,Z747,Z747⟩,(R Z1632 u24 24),(R u120 (R u104 Z2891 104) 120),Z4252⟩,⟨⟨Z925,Z7025,Z925,Z925⟩,(R u44 Z2175 44),(R u121 Z3142 121),Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5055,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R (R Z7056 u24 24) u88 88),Z932,Z932⟩,Z2214,Z3155⟩,⟨⟨(R Z191 u100 100),Z5462,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1186 85),(R (R Z7429 u24 24) u88 88),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R (R Z2432 u103 103) u112 112),Z3351⟩,⟨⟨Z560,(R (R Z6055 u24 24) u88 88),Z560,Z560⟩,⟨Z1476,Z7718,Z1476,Z1476⟩,Z2649,Z3663⟩,⟨⟨Z757,(R (R Z6719 u24 24) u88 88),Z757,Z757⟩,(R Z1656 u88 88),(R u120 (R Z2907 u88 88) 120),Z4368⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5158 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R (R Z7116 u24 24) u88 88),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u44 (R Z2245 u36 36) 44),Z3201⟩,⟨⟨(R u72 Z331 72),(R (R Z5709 u36 36) u100 100),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1329,Z7486,Z1329,Z1329⟩,(R u121 Z2519 121),Z3390⟩,⟨⟨Z656,(R (R Z6302 u24 24) u88 88),Z656,Z656⟩,Z1513,(R u120 Z2691 120),Z3753⟩,⟨⟨Z780,(R (R Z6820 u24 24) u88 88),Z780,Z780⟩,(R Z1763 u102 102),(R u121 Z2942 121),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5276 u36 36) u100 100),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1041 u88 88),Z7304,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u101 Z2322 101),Z3258⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5768 u36 36) u100 100) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),(R (R Z7639 u24 24) u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2577,Z3539⟩,⟨⟨Z687,(R (R Z6455 u24 24) u88 88),Z687,Z687⟩,Z1540,(R (R Z2774 u38 38) u56 56),Z3823⟩,⟨⟨(R u72 Z811 72),Z6928,(R u72 Z811 72),(R u72 Z811 72)⟩,(R u101 Z1901 101),(R u121 Z2980 121),(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5401 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z7386,Z1115,Z1115⟩,(R (R Z2377 u102 102) u112 112),Z3291⟩,⟨⟨(R u74 Z508 74),(R Z5799 u112 112),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1402 27),(R (R Z7659 u24 24) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2594,Z3614⟩,⟨⟨(R u74 Z715 74),(R (R Z6482 u24 24) u88 88),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u91 Z1591 91),(R Z2829 u56 56),Z4088⟩,⟨⟨Z898,(R (R Z6973 u24 24) u88 88),Z898,Z898⟩,(R Z2142 u10 10),Z3100,Z4999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5078 u36 36) u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z7072,Z936,Z936⟩,(R Z2221 u108 108),Z3174⟩,⟨⟨Z247,(R (R Z5550 u36 36) u100 100),Z247,Z247⟩,⟨(R u85 Z1190 85),(R (R Z7433 u24 24) u88 88),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2438,Z3357⟩,⟨⟨(R u74 Z592 74),Z6096,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u85 Z1487 85),Z7757,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2668 u36 36) u56 56),Z3713⟩,⟨⟨Z765,Z6777,Z765,Z765⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2930 121),Z4468⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5175 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z7125,Z1005,Z1005⟩,(R u37 Z2278 37),Z3205⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5716 u36 36) u100 100),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u74 Z1345 74),(R (R Z7503 u24 24) u88 88),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u121 Z2532 121),Z3446⟩,⟨⟨(R Z668 u69 69),Z6340,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1520,(R u101 Z2729 101),Z3763⟩,⟨⟨Z787,(R (R Z6826 u24 24) u88 88),Z787,Z787⟩,(R Z1788 u36 36),Z2946,Z4648⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5297 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1081 85),(R (R Z7334 u24 24) u88 88),(R u85 Z1081 85),(R u85 Z1081 85)⟩,Z2339,Z3264⟩,⟨⟨(R u74 Z491 74),(R (R (R Z5773 u36 36) u100 100) u112 112),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1388 91),(R (R Z7643 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2582,Z3569⟩,⟨⟨Z700,(R (R Z6469 u24 24) u88 88),Z700,Z700⟩,(R u27 Z1559 27),(R (R Z2779 u38 38) u56 56),Z3854⟩,⟨⟨(R u72 Z820 72),Z6936,(R u72 Z820 72),(R u72 Z820 72)⟩,(R u37 Z1971 37),(R u57 (R u27 Z3003 27) 57),(R (R Z4942 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z5417,Z139,Z139⟩,⟨(R u85 Z1129 85),Z7397,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2382,Z3297⟩,⟨⟨(R u27 Z518 27),(R Z5850 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R (R Z7676 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2618,Z3633⟩,⟨⟨Z724,(R (R Z6487 u24 24) u88 88),Z724,Z724⟩,(R u91 Z1598 91),(R u120 Z2839 120),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z910,(R (R Z6979 u24 24) u88 88),Z910,Z910⟩,Z2160,(R u57 Z3106 57),(R (R (R Z5014 u36 36) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5127,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z7086,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 Z2227 44),Z3182⟩,⟨⟨(R Z272 u38 38),(R (R Z5611 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7457,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2445,Z3375⟩,⟨⟨(R u74 Z605 74),Z6136,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1501,Z7789,Z1501,Z1501⟩,(R u120 Z2674 120),Z3742⟩,⟨⟨Z771,Z6787,Z771,Z771⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2934 121),(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5191,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z7136,Z1018,Z1018⟩,(R u101 Z2304 101),Z3209⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R Z5736 u112 112),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1355,(R (R Z7509 u24 24) u88 88),Z1355,Z1355⟩,Z2554,Z3470⟩,⟨⟨Z673,(R (R Z6355 u24 24) u88 88),Z673,Z673⟩,Z1529,(R u101 Z2738 101),Z3811⟩,⟨⟨Z796,Z6842,Z796,Z796⟩,(R (R Z1814 u100 100) u103 103),(R u57 Z2955 57),(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5376 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7340 u24 24) u88 88),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R Z2351 u38 38),Z3270⟩,⟨⟨(R u74 Z498 74),(R (R Z5780 u36 36) u100 100),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1392 91),(R (R Z7649 u24 24) u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2586,Z3575⟩,⟨⟨(R u74 Z704 74),(R (R Z6473 u24 24) u88 88),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u27 Z1570 27),Z2788,Z3874⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6942,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u121 Z2093 121),(R u121 (R u91 Z3029 91) 121),Z4963⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5443,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1139,Z7402,Z1139,Z1139⟩,Z2403,(R u120 Z3305 120)⟩,⟨⟨(R u91 Z544 91),(R (R Z5984 u24 24) u88 88),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),(R (R Z7680 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2632,Z3641⟩,⟨⟨Z735,(R (R Z6491 u24 24) u88 88),Z735,Z735⟩,Z1629,(R u120 Z2886 120),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨Z920,Z6990,Z920,Z920⟩,(R Z2164 u108 108),(R u121 Z3136 121),(R Z5022 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5152 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),(R (R Z7112 u24 24) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2235 44),Z3194⟩,⟨⟨(R Z322 u8 8),(R Z5635 u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7476,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u44 Z2454 44),Z3382⟩,⟨⟨Z622,(R (R Z6247 u24 24) u88 88),Z622,Z622⟩,⟨Z1507,Z7840,Z1507,Z1507⟩,Z2682,Z3747⟩,⟨⟨Z775,(R (R Z6794 u24 24) u88 88),Z775,Z775⟩,(R (R Z1735 u36 36) u38 38),(R u121 Z2938 121),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5269 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),Z7169,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u101 Z2313 101),Z3234⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z5761 u36 36) u100 100) u112 112),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1379 91),(R (R Z7633 u24 24) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2570,Z3491⟩,⟨⟨Z680,(R (R Z6451 u24 24) u88 88),Z680,Z680⟩,Z1534,(R u101 (R u85 Z2746 85) 101),Z3817⟩,⟨⟨(R Z803 u8 8),Z6875,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1885 37),(R u121 Z2976 121),Z4732⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5381 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z7349,Z1095,Z1095⟩,Z2361,Z3277⟩,⟨⟨(R u74 Z503 74),(R (R Z5788 u36 36) u100 100),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u27 Z1397 27),(R (R Z7655 u24 24) u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2590,Z3593⟩,⟨⟨(R u74 Z709 74),(R (R Z6477 u24 24) u88 88),(R u74 Z709 74),(R u74 Z709 74)⟩,(R u91 Z1584 91),Z2806,Z3882⟩,⟨⟨Z883,Z6955,Z883,Z883⟩,(R u121 Z2109 121),(R u44 Z3069 44),Z4988⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5452,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1167,(R (R Z7423 u24 24) u88 88),Z1167,Z1167⟩,Z2421,Z3322⟩,⟨⟨(R u91 Z554 91),Z6022,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R (R Z7684 u24 24) u88 88),Z1447,Z1447⟩,Z2644,Z3647⟩,⟨⟨Z750,Z6668,Z750,Z750⟩,Z1635,(R u120 (R u104 Z2893 104) 120),(R (R Z4275 u36 36) u100 100)⟩,⟨⟨Z926,Z7027,Z926,Z926⟩,(R u44 Z2179 44),(R u121 Z3143 121),(R Z5039 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5056,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z933,Z7058,Z933,Z933⟩,(R Z2217 u108 108),Z3158⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5474 u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1187 85),(R (R Z7430 u24 24) u88 88),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R (R Z2433 u103 103) u112 112),Z3352⟩,⟨⟨Z565,(R (R Z6056 u24 24) u88 88),Z565,Z565⟩,⟨(R u85 Z1481 85),Z7721,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2651,Z3665⟩,⟨⟨Z760,Z6729,Z760,Z760⟩,(R Z1657 u88 88),(R u57 Z2915 57),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5165 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R (R Z7117 u24 24) u88 88),Z989,Z989⟩,(R u44 Z2246 44),Z3202⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5710 u36 36) u100 100) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1330 u10 10),Z7487,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u121 Z2523 121),Z3430⟩,⟨⟨Z660,(R (R Z6304 u24 24) u88 88),Z660,Z660⟩,Z1515,(R Z2697 u100 100),Z3754⟩,⟨⟨Z781,(R (R Z6823 u24 24) u88 88),Z781,Z781⟩,Z1765,(R u121 Z2943 121),Z4592⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5278 u112 112),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1073 85),(R (R Z7308 u24 24) u88 88),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2325,Z3259⟩,⟨⟨(R u74 Z486 74),(R (R (R Z5769 u36 36) u100 100) u112 112),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1384 91),(R (R Z7640 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2578,Z3563⟩,⟨⟨Z691,(R (R Z6456 u24 24) u88 88),Z691,Z691⟩,Z1544,(R (R Z2776 u38 38) u56 56),Z3824⟩,⟨⟨(R u72 Z814 72),Z6930,(R u72 Z814 72),(R u72 Z814 72)⟩,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R u121 Z2981 121),Z4926⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5402 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1126 85),Z7390,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R (R Z2379 u102 102) u112 112),(R u120 Z3292 120)⟩,⟨⟨(R u74 Z509 74),(R Z5820 u112 112),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1404 27),(R (R Z7673 u24 24) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2600,Z3615⟩,⟨⟨(R u74 Z716 74),(R (R Z6484 u24 24) u88 88),(R u74 Z716 74),(R u74 Z716 74)⟩,(R u91 Z1592 91),(R u120 Z2833 120),(R Z4096 u112 112)⟩,⟨⟨Z901,(R (R Z6976 u24 24) u88 88),Z901,Z901⟩,Z2148,(R Z3101 u108 108),(R (R Z5002 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5094,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z7073,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2222,Z3177⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5587,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1194,Z7438,Z1194,Z1194⟩,Z2439,Z3359⟩,⟨⟨(R u74 Z593 74),(R (R Z6122 u24 24) u88 88),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u85 Z1493 85),Z7761,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2670 u36 36) u56 56),Z3726⟩,⟨⟨Z766,Z6779,Z766,Z766⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2931 121),(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5176 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z7128,Z1009,Z1009⟩,(R u37 Z2284 37),Z3206⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5718 u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u74 Z1347 74),(R (R Z7506 u24 24) u88 88),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2537,Z3456⟩,⟨⟨(R Z669 u69 69),Z6348,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1524,(R u101 Z2732 101),Z3784⟩,⟨⟨Z789,(R (R Z6827 u24 24) u88 88),Z789,Z789⟩,Z1811,(R u57 Z2950 57),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5311,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1083 85),(R (R Z7337 u24 24) u88 88),(R u85 Z1083 85),(R u85 Z1083 85)⟩,Z2341,Z3265⟩,⟨⟨(R u74 Z492 74),(R (R Z5774 u36 36) u100 100),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1389 91),(R (R Z7646 u24 24) u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2583,Z3570⟩,⟨⟨Z701,(R (R Z6470 u24 24) u88 88),Z701,Z701⟩,(R u27 Z1560 27),(R u120 Z2780 120),Z3861⟩,⟨⟨(R Z826 u112 112),Z6937,(R Z826 u112 112),(R Z826 u112 112)⟩,(R u37 Z1972 37),(R u57 (R u27 Z3012 27) 57),Z4954⟩⟩,⟨⟨⟨Z141,Z5431,Z141,Z141⟩,⟨(R u85 Z1130 85),(R (R Z7399 u24 24) u88 88),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2388,(R u120 Z3299 120)⟩,⟨⟨(R u27 Z531 27),(R Z5851 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),(R (R Z7677 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2623,Z3635⟩,⟨⟨Z726,(R (R Z6488 u24 24) u88 88),Z726,Z726⟩,Z1606,(R u120 Z2841 120),(R Z4164 u112 112)⟩,⟨⟨Z913,(R (R Z6980 u24 24) u88 88),Z913,Z913⟩,(R u74 Z2161 74),(R u57 Z3112 57),(R (R Z5018 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5141 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),(R (R Z7107 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2229 44),Z3184⟩,⟨⟨(R u72 Z287 72),(R (R Z5616 u36 36) u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7458,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u44 Z2447 44),Z3376⟩,⟨⟨(R Z616 u108 108),Z6146,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1502,Z7794,Z1502,Z1502⟩,Z2677,Z3743⟩,⟨⟨Z772,Z6788,Z772,Z772⟩,Z1712,(R u121 Z2935 121),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5192,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z7139,Z1029,Z1029⟩,(R u101 Z2307 101),Z3210⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R Z5737 u112 112),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u27 Z1363 27),(R (R Z7510 u24 24) u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2557,Z3472⟩,⟨⟨Z674,(R (R Z6356 u24 24) u88 88),Z674,Z674⟩,Z1530,(R u101 Z2740 101),Z3813⟩,⟨⟨(R Z798 u8 8),Z6846,(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z1815 u100 100),(R u121 Z2973 121),Z4692⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5377 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7341 u24 24) u88 88),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2353 u38 38),Z3271⟩,⟨⟨(R u74 Z499 74),(R (R Z5782 u36 36) u100 100),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1393 91),(R (R Z7650 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2587,Z3577⟩,⟨⟨Z705,(R (R Z6474 u24 24) u88 88),Z705,Z705⟩,(R u27 Z1571 27),(R u120 Z2790 120),Z3875⟩,⟨⟨(R u65 Z866 65),Z6943,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u121 Z2096 121),(R u121 (R u91 Z3038 91) 121),(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5445,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1141,Z7405,Z1141,Z1141⟩,Z2404,(R u120 Z3308 120)⟩,⟨⟨(R u91 Z546 91),Z5990,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),(R (R Z7681 u24 24) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2639,Z3642⟩,⟨⟨Z738,(R (R Z6492 u24 24) u88 88),Z738,Z738⟩,(R Z1630 u24 24),(R u120 (R u104 Z2888 104) 120),(R Z4228 u112 112)⟩,⟨⟨Z921,Z6999,Z921,Z921⟩,Z2170,(R u121 Z3137 121),Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5154 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R (R Z7113 u24 24) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2236 44),Z3196⟩,⟨⟨(R Z323 u8 8),Z5661,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7477,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u57 Z2490 57),Z3384⟩,⟨⟨Z640,(R (R Z6248 u24 24) u88 88),Z640,Z640⟩,⟨Z1509,Z7846,Z1509,Z1509⟩,(R u120 Z2684 120),Z3749⟩,⟨⟨Z776,Z6801,Z776,Z776⟩,(R Z1737 u38 38),(R u121 Z2939 121),(R (R (R Z4564 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z5270 u36 36) u100 100) u112 112),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1037 u88 88),(R (R Z7295 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u101 Z2316 101),Z3240⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5763 u36 36) u100 100),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1380 91),(R (R Z7634 u24 24) u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2571,Z3495⟩,⟨⟨Z681,(R (R Z6452 u24 24) u88 88),Z681,Z681⟩,Z1535,Z2753,Z3820⟩,⟨⟨Z806,Z6876,Z806,Z806⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2977 121),Z4904⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5383 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,Z7350,Z1112,Z1112⟩,Z2362,Z3280⟩,⟨⟨(R u74 Z504 74),(R Z5789 u112 112),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1399 27),(R (R Z7656 u24 24) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2591,Z3595⟩,⟨⟨(R u74 Z710 74),(R (R Z6478 u24 24) u88 88),(R u74 Z710 74),(R u74 Z710 74)⟩,(R u91 Z1585 91),Z2819,Z3886⟩,⟨⟨Z884,Z6956,Z884,Z884⟩,Z2112,Z3091,Z4993⟩⟩,⟨⟨⟨Z175,Z5455,Z175,Z175⟩,⟨Z1168,(R (R Z7424 u24 24) u88 88),Z1168,Z1168⟩,Z2424,Z3326⟩,⟨⟨(R u91 Z555 91),Z6024,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1469 u21 21),(R (R Z7685 u24 24) u88 88),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2645,Z3649⟩,⟨⟨Z751,Z6682,Z751,Z751⟩,Z1648,(R u120 (R u104 Z2897 104) 120),(R (R Z4276 u36 36) u100 100)⟩,⟨⟨Z929,Z7029,Z929,Z929⟩,Z2207,(R u121 Z3144 121),(R Z5040 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5062,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z7068,Z934,Z934⟩,(R Z2219 u108 108),Z3172⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5478,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1188 85),(R (R Z7431 u24 24) u88 88),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2434 u103 103),Z3353⟩,⟨⟨(R u44 Z574 44),Z6086,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u85 Z1482 85),Z7724,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2656,Z3666⟩,⟨⟨Z761,(R (R Z6736 u24 24) u88 88),Z761,Z761⟩,(R Z1658 u88 88),(R u57 Z2924 57),(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5170,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z7118,Z1003,Z1003⟩,(R u44 (R Z2249 u36 36) 44),Z3203⟩,⟨⟨(R u72 Z334 72),(R (R Z5714 u36 36) u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1331 u10 10),(R (R Z7501 u24 24) u88 88),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u121 Z2525 121),Z3441⟩,⟨⟨(R Z665 u69 69),Z6334,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1518,Z2700,Z3756⟩,⟨⟨Z783,(R (R Z6824 u24 24) u88 88),Z783,Z783⟩,(R Z1786 u36 36),(R u121 Z2944 121),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5285 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1075 85),(R (R Z7332 u24 24) u88 88),(R u85 Z1075 85),(R u85 Z1075 85)⟩,Z2329,Z3260⟩,⟨⟨(R u74 Z488 74),(R (R (R Z5771 u36 36) u100 100) u112 112),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1385 91),(R (R Z7641 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2579,Z3564⟩,⟨⟨(R Z694 u10 10),(R (R Z6458 u24 24) u88 88),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1546,(R (R Z2777 u38 38) u56 56),Z3830⟩,⟨⟨Z815,(R (R Z6934 u24 24) u88 88),Z815,Z815⟩,(R u37 Z1969 37),(R u121 Z2982 121),(R (R Z4927 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5415,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1127 85),Z7392,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2380 u102 102),Z3294⟩,⟨⟨(R u74 Z510 74),(R Z5822 u112 112),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1421 91),(R (R Z7674 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2604,Z3619⟩,⟨⟨Z717,(R (R Z6485 u24 24) u88 88),Z717,Z717⟩,(R u91 Z1596 91),(R u120 Z2834 120),Z4112⟩,⟨⟨Z906,(R (R Z6977 u24 24) u88 88),Z906,Z906⟩,(R u74 Z2150 74),(R Z3102 u108 108),(R Z5005 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5099,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),(R (R Z7083 u24 24) u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2224 44),Z3178⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5596,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1199 u88 88),Z7440,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u44 Z2441 44),Z3372⟩,⟨⟨(R u74 Z602 74),(R (R Z6124 u24 24) u88 88),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1496,Z7768,Z1496,Z1496⟩,(R (R Z2672 u36 36) u56 56),Z3727⟩,⟨⟨Z768,(R (R Z6781 u24 24) u88 88),Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2932 121),Z4504⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5177 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),Z7132,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u37 Z2285 37),Z3207⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R Z5725 u112 112),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u74 Z1350 74),(R (R Z7507 u24 24) u88 88),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2541,Z3465⟩,⟨⟨(R Z670 u69 69),(R (R Z6353 u24 24) u88 88),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1527,(R u101 Z2734 101),Z3799⟩,⟨⟨Z790,(R (R Z6828 u24 24) u88 88),Z790,Z790⟩,(R (R Z1812 u100 100) u103 103),(R u57 Z2952 57),(R Z4664 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5317 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1086 85),(R (R Z7338 u24 24) u88 88),(R u85 Z1086 85),(R u85 Z1086 85)⟩,Z2345,Z3267⟩,⟨⟨(R u74 Z496 74),(R (R Z5776 u36 36) u100 100),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1390 91),(R (R Z7647 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2584,Z3572⟩,⟨⟨(R u74 Z702 74),(R (R Z6471 u24 24) u88 88),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u27 Z1565 27),(R u120 Z2781 120),Z3866⟩,⟨⟨(R Z852 u21 21),Z6940,(R Z852 u21 21),(R Z852 u21 21)⟩,(R u37 Z1973 37),(R u57 (R u27 Z3014 27) 57),Z4957⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5432,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1131 85),Z7400,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2389,(R u120 Z3301 120)⟩,⟨⟨Z534,(R Z5852 u112 112),Z534,Z534⟩,⟨(R u91 Z1425 91),(R (R Z7678 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2626,Z3637⟩,⟨⟨Z728,(R (R Z6489 u24 24) u88 88),Z728,Z728⟩,Z1622,Z2847,Z4180⟩,⟨⟨Z914,(R (R Z6981 u24 24) u88 88),Z914,Z914⟩,(R u74 Z2162 74),(R u57 Z3118 57),(R (R Z5020 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5146,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R (R Z7108 u24 24) u88 88),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2230 44),Z3187⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5618 u112 112),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7474,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u44 Z2448 44),Z3378⟩,⟨⟨Z619,Z6148,Z619,Z619⟩,⟨Z1504,Z7835,Z1504,Z1504⟩,(R u120 Z2678 120),Z3745⟩,⟨⟨Z773,Z6789,Z773,Z773⟩,(R (R Z1733 u36 36) u38 38),(R u121 Z2936 121),Z4544⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5258 u36 36) u100 100),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1031,Z7140,Z1031,Z1031⟩,(R u101 Z2310 101),Z3211⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z5758 u36 36) u100 100),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u27 Z1377 27),(R (R Z7511 u24 24) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2560,Z3475⟩,⟨⟨Z675,(R (R Z6449 u24 24) u88 88),Z675,Z675⟩,Z1532,(R u101 (R u85 Z2742 85) 101),Z3814⟩,⟨⟨(R Z799 u8 8),Z6854,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 Z1879 37),(R u121 Z2974 121),Z4724⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5379 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7342 u24 24) u88 88),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2354 u38 38),Z3274⟩,⟨⟨(R u74 Z500 74),(R (R Z5786 u36 36) u100 100),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1395 27),(R (R Z7651 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2588,Z3578⟩,⟨⟨Z706,(R (R Z6475 u24 24) u88 88),Z706,Z706⟩,(R u27 Z1572 27),(R u120 Z2792 120),Z3879⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6945,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u121 Z2102 121),(R u121 (R u91 Z3040 91) 121),Z4976⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5447 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1147 u88 88),Z7406,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2406,(R Z3313 u112 112)⟩,⟨⟨(R u91 Z548 91),Z5992,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R (R Z7682 u24 24) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2641,Z3644⟩,⟨⟨Z739,Z6596,Z739,Z739⟩,(R Z1631 u24 24),(R u120 Z2890 120),Z4244⟩,⟨⟨Z922,Z7007,Z922,Z922⟩,(R u44 Z2172 44),(R u121 Z3138 121),(R Z5029 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5155 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R (R Z7114 u24 24) u88 88),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 Z2239 44),Z3198⟩,⟨⟨(R Z324 u8 8),(R (R Z5671 u36 36) u100 100),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7479,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u57 Z2506 57),Z3385⟩,⟨⟨Z642,Z6294,Z642,Z642⟩,⟨Z1511,Z7848,Z1511,Z1511⟩,(R u120 Z2686 120),Z3750⟩,⟨⟨Z777,(R (R Z6818 u24 24) u88 88),Z777,Z777⟩,(R (R Z1760 u100 100) u102 102),(R u121 Z2940 121),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5271 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),Z7296,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u101 Z2317 101),Z3245⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5765 u36 36) u100 100),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1381 91),(R (R Z7637 u24 24) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2573,Z3508⟩,⟨⟨Z685,(R (R Z6453 u24 24) u88 88),Z685,Z685⟩,Z1537,Z2760,Z3821⟩,⟨⟨(R u72 Z808 72),(R (R Z6889 u24 24) u88 88),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u101 Z1898 101),(R u121 Z2978 121),Z4906⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5397 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,Z7360,Z1113,Z1113⟩,Z2374,Z3283⟩,⟨⟨(R u74 Z506 74),Z5793,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1400 27),(R (R Z7657 u24 24) u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2592,Z3603⟩,⟨⟨Z713,(R (R Z6479 u24 24) u88 88),Z713,Z713⟩,(R u91 Z1586 91),Z2821,Z3890⟩,⟨⟨Z894,(R (R Z6971 u24 24) u88 88),Z894,Z894⟩,Z2117,Z3096,Z4994⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5457 u112 112),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1169 u21 21) u24 24),(R (R Z7425 u24 24) u88 88),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R (R Z2429 u103 103) u112 112),Z3339⟩,⟨⟨(R u91 Z557 91),(R (R Z6053 u24 24) u88 88),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,(R (R Z7686 u24 24) u88 88),Z1470,Z1470⟩,Z2646,Z3651⟩,⟨⟨Z753,Z6684,Z753,Z753⟩,(R Z1653 u88 88),(R u120 (R u104 Z2899 104) 120),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨Z930,Z7031,Z930,Z930⟩,Z2209,(R u121 Z3149 121),(R Z5041 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25981 ok25981)
