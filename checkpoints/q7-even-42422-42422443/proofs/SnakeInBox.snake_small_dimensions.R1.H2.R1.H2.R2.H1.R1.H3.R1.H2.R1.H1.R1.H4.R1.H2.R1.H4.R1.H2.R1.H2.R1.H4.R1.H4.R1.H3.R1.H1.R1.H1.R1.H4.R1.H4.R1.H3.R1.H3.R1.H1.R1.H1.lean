import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25842 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 12013600776) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 8707601881097975398432) (lf 106115691323553) (lf 106115691323553)) (lf 68726792478821)) (node (node (lf 918828892453732493) (lf 107213658980392) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906218125) (lf 1112518861070893088) (lf 15906218125) (lf 15906218125)) (lf 15906480269) (lf 1135041811574325428)) (node (node (lf 1253513) (lf 1135032463510175844) (lf 1253513) (lf 1253513)) (node (lf 12416622757) (lf 7674728314962298044424) (lf 12416622757) (lf 12416622757)) (lf 123159665344664) (lf 16913268928)) (node (node (lf 999903581619609754) (lf 6862945485923151052828) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 68723570860077) (lf 114359947362336) (lf 68723570860077) (lf 68723570860077)) (lf 15101321437) (lf 3293511))) (node (node (node (lf 9463472261) (lf 107214867136570) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 1112492471449255948) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 999887084515278880) (lf 1614019) (lf 1614019)) (lf 130307430383788)) (node (node (lf 936845490254913672) (lf 1026927929101942830) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11879702695) (lf 129749620408371) (lf 11879702695) (lf 11879702695)) (lf 114912724066449) (lf 16980599003)) (node (node (lf 981886983952629915) (lf 954848892573876252) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466535) (lf 129751768203276) (lf 1466535) (lf 1466535)) (lf 14967070875) (lf 3375385)) (node (node (lf 106113677910161) (lf 8412553052910864777244) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187741) (lf 120958090969136) (lf 106115557187741) (lf 106115557187741)) (lf 1843361) (lf 3490135))) (node (node (node (lf 11208302727) (lf 109964250251288) (lf 11208302727) (lf 11208302727)) (node (lf 11879653513) (lf 11812134960) (lf 11879653513) (lf 11879653513)) (node (lf 98531217821735768159698950) (lf 8117504231320823922724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 811091)) (node (node (lf 954848893111255172) (lf 1026927929907249210) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11216124835161333678124) (lf 96766150443016) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1531287650685304900) (lf 139105067180253)) (node (node (lf 88521223397517) (lf 864785696119324716) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 8191093036038052151308) (lf 8120639529) (lf 8120639529)) (lf 139103053717661) (lf 3408169)) (node (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 14898937926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15369789605) (lf 3539301))) (node (node (node (lf 7379382255801213173892) (lf 107212853608476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350157) (lf 16577691740) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 999906875724578884) (lf 1695949) (lf 1695949)) (lf 8389599349)) (node (node (lf 14429642887) (lf 138551888470140) (lf 14429642887) (lf 14429642887)) (node (lf 864788446778294416) (lf 8191047997842755108872) (lf 864788446778294416) (lf 864788446778294416)) (lf 52232641470535) (lf 2089211)) (node (node (lf 14832607389) (lf 1135030261064368224) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559963) (lf 8191345237617185357836) (lf 105016045559963) (lf 105016045559963)) (lf 140202833862815) (lf 3277117)) (node (node (lf 99517145063587) (lf 810742498443296812) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114341567) (lf 8707655920994969059354) (lf 17114341567) (lf 17114341567)) (lf 15504023753) (lf 3359091)))) (node (node (node (node (lf 9518817198302440800262) (lf 3473791) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 11745435815) (lf 1112477078017802248) (lf 11745435815) (lf 11745435815)) (node (lf 12953559225) (lf 8191147090228696973344) (lf 12953559225) (lf 12953559225)) (lf 68727060930605)) (node (node (lf 114908697043081) (lf 878304193461829676) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915728511117) (lf 1112496871911751728) (lf 103915728511117) (lf 103915728511117)) (lf 6376005711) (lf 974935)) (node (node (lf 12416458905) (lf 13087211632) (lf 12416458905) (lf 12416458905)) (node (lf 16443154597) (lf 8117504215927661133832) (lf 16443154597) (lf 16443154597)) (lf 1794139) (lf 3547567)) (node (node (lf 35736342749209) (lf 756690507358601244) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311925) (lf 96768029491236) (lf 68723839311925) (lf 68723839311925)) (lf 1843423) (lf 3342667))) (node (node (node (lf 1155205) (lf 117660831580246) (lf 1155205) (lf 1155205)) (node (lf 10920724719606218145800) (lf 1112510063635562508) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459221260487139394) (lf 6936768495413189017636) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 17047535790)) (node (node (lf 1237139) (lf 878307492533633076) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 1112511168515915868) (lf 1450033) (lf 1450033)) (lf 8265082710607389065360) (lf 1144052860663316666)) (node (node (lf 18143888236557) (lf 1134992877669023772) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 6051252709085342334988) (lf 2023615) (lf 2023615)) (lf 53332555816989) (lf 3162395)) (node (node (lf 123705863938193) (lf 9371783744745506291740) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 12617039932) (lf 139100906021021) (lf 139100906021021)) (lf 7181492323) (lf 3244381))) (node (node (node (lf 1188972293469052934) (lf 878294296783290396) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12550791341) (lf 12617441340) (lf 12550791341) (lf 12550791341)) (node (lf 13490495625) (lf 8117450194722365145136) (lf 13490495625) (lf 13490495625)) (lf 2056437)) (node (node (lf 954862087519273092) (lf 109964250579008) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 97318524526737) (lf 114358336749576) (lf 97318524526737) (lf 97318524526737)) (lf 1745107) (lf 16980549853)) (node (node (lf 14832345243) (lf 1144008873016803372) (lf 14832345243) (lf 14832345243)) (node (lf 12416622745) (lf 8707655913298387664908) (lf 12416622745) (lf 12416622745)) (lf 9298167940976811278492) (lf 3211569)) (node (node (lf 1859747) (lf 9298167905236374257692) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 129756331606096) (lf 4362592315) (lf 4362592315)) (lf 15906676901) (lf 3457383))) (node (node (node (lf 7379454317793767399556) (lf 878304192522305566) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 15838666860) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794255) (lf 8707800059272789360708) (lf 1794255) (lf 1794255)) (lf 8389566565)) (node (node (lf 31338296188937) (lf 116561319690324) (lf 31338296188937) (lf 31338296188937)) (node (lf 417827) (lf 6936696422425988169736) (lf 417827) (lf 417827)) (lf 14967038103) (lf 17114587327)) (node (node (lf 52229017165851) (lf 6346391615862070296604) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001394393243) (lf 103364428267546) (lf 138001394393243) (lf 138001394393243)) (lf 8265145767599913156766) (lf 3440961)) (node (node (lf 95119098552453) (lf 1135001672419770412) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 8117450182627737239578) (lf 12819226783) (lf 12819226783)) (lf 15436906696) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 138551552344075) (lf 1597573) (lf 1597573)) (node (lf 11745419399) (lf 12013633548) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 8117414157129253093408) (lf 106115288670369) (lf 106115288670369)) (lf 13429788193594314407980)) (node (node (lf 97317584773257) (lf 1008913530458210348) (lf 97317584773257) (lf 97317584773257)) (node (lf 130304812884133) (lf 882808893070671932) (lf 130304812884133) (lf 130304812884133)) (lf 1827023) (lf 206716307161204)) (node (node (lf 85232590831888008332066826) (lf 711654512695427100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516135) (lf 90169349013516) (lf 516135) (lf 516135)) (lf 6241869851) (lf 3227913)) (node (node (lf 53328528777241) (lf 9297933718055750565916) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810909) (lf 114360215797796) (lf 68723570810909) (lf 68723570810909)) (lf 15101321377) (lf 3260753))) (node (node (node (lf 1613957) (lf 9664593931) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 12013797408) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 7231970443788607258660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 202317723697232)) (node (node (lf 14161240211) (lf 1035935128759353396) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 6051162634893771505672) (lf 62125695688745) (lf 62125695688745)) (lf 1008921229187940496) (lf 14020088513050675347548)) (node (node (lf 51129237069837) (lf 86871083188254) (lf 51129237069837) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 720652910891106316) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725718556701) (lf 3211553)) (node (node (lf 123708011454609) (lf 1008916278163537948) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557073053) (lf 129754989428796) (lf 106115557073053) (lf 106115557073053)) (lf 59930162520133) (lf 3162463))) (node (node (node (lf 145138219417609) (lf 878304192388087836) (lf 145138219417609) (lf 145138219417609)) (node (lf 11678351522) (lf 16577495108) (lf 11678351522) (lf 11678351522)) (node (lf 14027399305) (lf 990888681219342384) (lf 14027399305) (lf 14027399305)) (lf 2023651)) (node (node (lf 10268893331) (lf 1135014321366990912) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 5903651732698609958920) (lf 106114751766697) (lf 106114751766697)) (lf 14832804037) (lf 16980353213)) (node (node (lf 10805813389) (lf 864793392700719162) (lf 10805813389) (lf 10805813389)) (node (lf 864792845361676440) (lf 7674728317161321299980) (lf 864792845361676440) (lf 864792845361676440)) (lf 69825498701911) (lf 3375413)) (node (node (lf 55528894308389) (lf 9371972895929856196636) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 6051252716781923729434) (lf 4228341791) (lf 4228341791)) (lf 130307497435301) (lf 3244397))) (node (node (node (lf 147336437276682) (lf 878296496611885096) (lf 147336437276682) (lf 147336437276682)) (node (lf 12685025453) (lf 1112479278651703328) (lf 12685025453) (lf 12685025453)) (node (lf 14832771277) (lf 1062963868517138502) (lf 14832771277) (lf 14832771277)) (lf 7852564533)) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 8707583853505326350344) (lf 1466531) (lf 1466531)) (lf 15101255881) (lf 17114833089)) (node (node (lf 105014166282395) (lf 7822131141761518780444) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 120956614574106) (lf 1548349) (lf 1548349)) (lf 1843297) (lf 3195205)) (node (node (lf 125905424130181) (lf 123158725001312) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 8191291202118238208026) (lf 35738221944865) (lf 35738221944865)) (lf 15302459560) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 107213659177000) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1112477078286237708) (lf 22542605918217) (lf 22542605918217)) (node (lf 7121298999747529801888) (lf 8191237162221244547104) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139104127590573)) (node (node (lf 792721505079361672) (lf 107213927415852) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1433647) (lf 1062957276212330564) (lf 1433647) (lf 1433647)) (lf 184725470322766) (lf 8523849851)) (node (node (lf 102815008792731) (lf 810733704497758236) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 9395814412) (lf 1564857) (lf 1564857)) (lf 16846135515) (lf 3244301)) (node (node (lf 10625756967207516225564) (lf 783712105122873372) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714816837451367415836) (lf 103365904662576) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15101305041) (lf 3359063))) (node (node (node (lf 2617319431) (lf 139651064135806) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 11006828580) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504854511682) (lf 8707745998485074772004) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1007733)) (node (node (lf 12147957893) (lf 878307492936286266) (lf 12147957893) (lf 12147957893)) (node (lf 62126769446957) (lf 8190984947447971807240) (lf 62126769446957) (lf 62126769446957)) (lf 1744981) (lf 14020088509751603462204)) (node (node (lf 51131384602653) (lf 783718703803252776) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543145) (lf 6936714439023520940044) (lf 4362543145) (lf 4362543145)) (lf 12839492372788973043740) (lf 3195173)) (node (node (lf 8265006124671490523280) (lf 8412670146501176623132) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100905971885) (lf 122058944790596) (lf 139100905971885) (lf 139100905971885)) (lf 13134604257418382426148) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 963877533110681628) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 13960110160) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 8117450201319434911804) (lf 876623) (lf 876623)) (lf 1859795)) (node (node (lf 10671546515) (lf 125357748936804) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 7231817306008113594376) (lf 864788446912544936) (lf 864788446912544936)) (lf 1745093) (lf 2089087)) (node (node (lf 121506840682637) (lf 138551888052348) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751533025091634) (lf 936825693676290060) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 105785658228184424664186958) (lf 3522871)) (node (node (lf 10773348927599102173218) (lf 1144000075715772444) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8523341855) (lf 8117288053041151606810) (lf 8523341855) (lf 8523341855)) (lf 1612353544697692198) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 1008913530189774888) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 98417028677664) (lf 11611185293) (lf 11611185293)) (lf 15906480325) (lf 16980549813)) (node (node (lf 10805780617) (lf 1135030264486920288) (lf 10805780617) (lf 10805780617)) (node (lf 11363716799950966136882) (lf 8117306057544056471560) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15101239449) (lf 17047716032)) (node (node (lf 122606218076311) (lf 711654511084814364) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311931) (lf 96767761055776) (lf 68723839311931) (lf 68723839311931)) (lf 53332555735073) (lf 3342661)) (node (node (lf 8412490009117514285188) (lf 123153356292192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238511067168) (lf 7231862355198526914592) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1941613) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 16577003528) (lf 6912548903) (lf 6912548903)) (node (lf 12953575601) (lf 7231916398394055458848) (lf 12953575601) (lf 12953575601)) (lf 68726792478765)) (node (node (lf 918828892453707908) (lf 1135014319756378152) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511141) (lf 882803944261713956) (lf 103915728511141) (lf 103915728511141)) (lf 8707854109071898083468) (lf 991351)) (node (node (lf 1515673) (lf 126456924340326) (lf 1515673) (lf 1515673)) (node (lf 12685058213) (lf 8117450172732132589576) (lf 12685058213) (lf 12685058213)) (lf 117661972889752) (lf 3252619)) (node (node (lf 999903581619609750) (lf 7822176177757792567324) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723570860061) (lf 120957017227296) (lf 68723570860061) (lf 68723570860061)) (lf 15101321437) (lf 3342663))) (node (node (node (lf 1122437) (lf 107215269789760) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145828) (lf 98415686500364) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728707) (lf 1062937480237989920) (lf 1728707) (lf 1728707)) (lf 138554371571884)) (node (node (lf 7674638256168252833928) (lf 107214061568046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 135805524607046) (lf 12819243183) (lf 12819243183)) (lf 123709085556881) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 1008892088102420508) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466519) (lf 5903651734897633214476) (lf 1466519) (lf 1466519)) (lf 14698569883) (lf 3408153)) (node (node (lf 88521223381137) (lf 837755300114546716) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472891) (lf 122057602613296) (lf 139101174472891) (lf 139101174472891)) (lf 15101206689) (lf 3539287))) (node (node (node (lf 91269532549255) (lf 1026927927625547800) (lf 91269532549255) (lf 91269532549255)) (node (lf 12416524425) (lf 16577331248) (lf 12416524425) (lf 12416524425)) (node (lf 14027399365) (lf 8707709976285125509168) (lf 14027399365) (lf 14027399365)) (lf 679987)) (node (node (lf 954862087519273106) (lf 1035935129162006586) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11216124835161333661736) (lf 103363220307976) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1531287651155091524) (lf 139105067180221)) (node (node (lf 103914654638235) (lf 109962706681900) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 8707601870102859120652) (lf 8120639513) (lf 8120639513)) (lf 9298167940976811344076) (lf 3424553)) (node (node (lf 1351843) (lf 9371909845535072895004) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401632412) (lf 15838576710) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 125909316706469) (lf 3359079))) (node (node (node (lf 7379454313395251101828) (lf 107212853674012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477755949) (lf 14899634270) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679555) (lf 1062957271447289924) (lf 1679555) (lf 1679555)) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 139651400097918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 8707556831907562078216) (lf 1466419) (lf 1466419)) (lf 52232641372183) (lf 17114816735)) (node (node (lf 121508719730829) (lf 9664659568) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528627387) (lf 87971265249306) (lf 138001528627387) (lf 138001528627387)) (lf 140202699612319) (lf 3309885)) (node (node (lf 125905424130211) (lf 1008900882047959084) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 7231970438291049119770) (lf 12819325103) (lf 12819325103)) (lf 15504023721) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 98415418064904) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 8707655924293503942688) (lf 106115557105825) (lf 106115557105825)) (lf 68726792429613)) (node (node (lf 97317584773261) (lf 878307491996762156) (lf 97317584773261) (lf 97317584773261)) (node (lf 130304812916909) (lf 98418102419504) (lf 130304812916909) (lf 130304812916909)) (lf 6375989319) (lf 2089207)) (node (node (lf 12416393353) (lf 138551552344176) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 8707854069482969071624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376104027) (lf 3383707)) (node (node (lf 53328528793625) (lf 9371702679952213475356) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311917) (lf 103365099356196) (lf 68723839311917) (lf 68723839311917)) (lf 15101321377) (lf 3178833))) (node (node (node (lf 11074117765) (lf 123158389719136) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 999897532962947084) (lf 97318121824421) (lf 97318121824421)) (node (lf 178126521409602) (lf 7231916400593078714404) (lf 178126521409602) (lf 178126521409602)) (lf 15436726446)) (node (node (lf 1269907) (lf 109964250480692) (lf 1269907) (lf 1269907)) (node (lf 26941189365801) (lf 1062970466325332060) (lf 26941189365801) (lf 26941189365801)) (lf 941365585509941392) (lf 2072701)) (node (node (lf 33537319477275) (lf 1144000076923781148) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 6493974566855176880140) (lf 1368215) (lf 1368215)) (lf 68725987057749) (lf 3195163)) (node (node (lf 123708011454621) (lf 900825489059872796) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 114361826410556) (lf 106115557138605) (lf 106115557138605)) (lf 15504023779) (lf 3277149))) (node (node (node (lf 145137145552902) (lf 878296495806578716) (lf 145137145552902) (lf 145137145552902)) (node (lf 12550774947) (lf 16577429564) (lf 12550774947) (lf 12550774947)) (node (lf 13490495625) (lf 8191237171017337569328) (lf 13490495625) (lf 13490495625)) (lf 2007251)) (node (node (lf 2080579607) (lf 1026927930309902400) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 120955406614536) (lf 106114751783081) (lf 106114751783081)) (lf 121510330785989) (lf 16980549821)) (node (node (lf 103914386186381) (lf 864786795630952494) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526441) (lf 7231970430594467725324) (lf 12953526441) (lf 12953526441)) (lf 9298154428528259072156) (lf 3244337)) (node (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 122060555403356) (lf 4362592303) (lf 4362592303)) (lf 16443547845) (lf 3391851))) (node (node (node (lf 106507) (lf 109964250300446) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 16577822828) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794243) (lf 8707854102468317904964) (lf 1794243) (lf 1794243)) (lf 8389566549)) (node (node (lf 1261038684137005078) (lf 1135023667417153620) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 417811) (lf 7231844327605877866504) (lf 417811) (lf 417811)) (lf 1108007568553951382) (lf 17114816735)) (node (node (lf 52228882915351) (lf 6420178592157042720796) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325083) (lf 107762474844186) (lf 12819325083) (lf 12819325083)) (lf 9371954918371161194654) (lf 3522881)) (node (node (lf 125905692598437) (lf 1008905280094470196) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8707745992987516633114) (lf 17114325167) (lf 17114325167)) (lf 15436906664) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 107212585435160) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 16577036300) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 882793492593016864) (lf 12953526449) (lf 12953526449)) (lf 13429788191944845590572)) (node (node (lf 114909770817673) (lf 1026927928967725100) (lf 114909770817673) (lf 114909770817673)) (node (lf 130303739076749) (lf 990895284127760444) (lf 130303739076749) (lf 130303739076749)) (lf 1712209) (lf 1693419988264583224)) (node (node (lf 85232590957989897477251082) (lf 756690508969213980) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516119) (lf 96766418878476) (lf 516119) (lf 516119)) (lf 6376087579) (lf 3326217)) (node (node (lf 53330676293661) (lf 7822203199355556839452) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570745373) (lf 120957285662756) (lf 68723570745373) (lf 68723570745373)) (lf 15101305041) (lf 3293521))) (node (node (node (lf 13221798021) (lf 13087408240) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 16577200160) (lf 11342766217) (lf 11342766217)) (node (lf 8412634141899923931268) (lf 8707709969688055742500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 202317723697200)) (node (node (lf 12147957907) (lf 107214464221236) (lf 12147957907) (lf 12147957907)) (node (lf 62126769446959) (lf 6493884492663606050824) (lf 62126769446959) (lf 62126769446959)) (lf 5839167571) (lf 14020088513050675347516)) (node (node (lf 51131384569883) (lf 86871083253790) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 8117288045344570212364) (lf 4362543157) (lf 4362543157)) (lf 12839492374438441861204) (lf 3277089)) (node (node (lf 8264866511433774596240) (lf 109961632677916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472877) (lf 13153910852) (lf 139101174472877) (lf 139101174472877)) (lf 64328745918533) (lf 3211615))) (node (node (node (lf 84122371432583) (lf 878307490923020316) (lf 84122371432583) (lf 84122371432583)) (node (lf 12483674284) (lf 1466438) (lf 12483674284) (lf 12483674284)) (node (lf 1646729) (lf 999895880608301104) (lf 1646729) (lf 1646729)) (lf 2056419)) (node (node (lf 10671562903) (lf 116561655914580) (lf 10671562903) (lf 10671562903)) (node (lf 97318390276241) (lf 6051225685288554807304) (lf 97318390276241) (lf 97318390276241)) (lf 16443482325) (lf 139104664527037)) (node (node (lf 12684894365) (lf 1026926277821235264) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 8117450174931155845132) (lf 1531963) (lf 1531963)) (lf 53332690001951) (lf 3391797)) (node (node (lf 55528894341157) (lf 85769960947740) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 6936696432321592819738) (lf 8523341883) (lf 8523341883)) (lf 134705543946405) (lf 3260781))) (node (node (node (lf 147337511018506) (lf 878300894658461736) (lf 147337511018506) (lf 147337511018506)) (node (lf 11879686285) (lf 1112485875721568288) (lf 11879686285) (lf 11879686285)) (node (lf 15906513101) (lf 1062971565098647622) (lf 15906513101) (lf 15906513101)) (lf 7852433461)) (node (node (lf 1253527) (lf 1026943873429831776) (lf 1253527) (lf 1253527)) (node (lf 1466515) (lf 6936714436824497684488) (lf 1466515) (lf 1466515)) (lf 15101255833) (lf 17114603713)) (node (node (lf 122606352326811) (lf 7895918118056491204636) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 122056126218266) (lf 35738222026805) (lf 35738222026805)) (lf 53332690051153) (lf 3227973)) (node (node (lf 125906229502117) (lf 123158725066848) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 8707854079378573721626) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315742819) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 107213927612460) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 806234502648332300) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 8707745996286051516448) (lf 1597507) (lf 1597507)) (lf 139104127393965)) (node (node (lf 936836693155217544) (lf 1135014320024813612) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11879702695) (lf 1112518863486812228) (lf 11879702695) (lf 11879702695)) (lf 1513271053890756686) (lf 8389615675)) (node (node (lf 120409073901723) (lf 837755302262030364) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 114358605185036) (lf 1515671) (lf 1515671)) (lf 14832853147) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 9371729701549977747484) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899516968988) (lf 107763951239216) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15101304993) (lf 3408215))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 4764803079) (lf 4764803079)) (node (lf 12416524453) (lf 16577232932) (lf 12416524453) (lf 12416524453)) (node (lf 12027664488512300269574) (lf 936838887815823396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 958547)) (node (node (lf 14295670937) (lf 109964250529850) (lf 14295670937) (lf 14295670937)) (node (lf 62126769446953) (lf 84671522357256) (lf 62126769446953) (lf 62126769446953)) (lf 51132995625029) (lf 16980599021)) (node (node (lf 51131384569869) (lf 864783497096069160) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543129) (lf 7231862344203410636812) (lf 4362543129) (lf 4362543129)) (lf 12839492374438441811996) (lf 3227941)) (node (node (lf 1335331) (lf 954848890426392604) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 129755526299716) (lf 139100905971869) (lf 139100905971869)) (lf 13134604253569890156580) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 1008892084880637963) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 13959618640) (lf 33538393350181) (lf 33538393350181)) (node (lf 647179) (lf 8707746011679214305340) (lf 647179) (lf 647179)) (lf 1728691)) (node (node (lf 14429642899) (lf 126457260564582) (lf 14429642899) (lf 14429642899)) (node (lf 797232803100295312) (lf 693629114103578632) (lf 797232803100295312) (lf 797232803100295312)) (lf 2007253) (lf 1720444884832141374)) (node (node (lf 121508719763613) (lf 1008922874427998292) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 1062926485121712140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 105784551419033653416149022) (lf 3359035)) (node (node (lf 10773348927599370608674) (lf 9372080982320913285148) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575611) (lf 8707583863400931000346) (lf 12953575611) (lf 12953575611)) (lf 1892579) (lf 3441009))) (node (node (node (lf 774704907479523460) (lf 1026927928699289640) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218149) (lf 936847139521822752) (lf 15906218149) (lf 15906218149)) (lf 13758931085) (lf 16443547861)) (node (node (lf 12416458905) (lf 1035953271707844708) (lf 12416458905) (lf 12416458905)) (node (lf 11363716797751741530148) (lf 7231916385199915925512) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 14295834777) (lf 139654889996480)) (node (node (lf 122608365592731) (lf 9297870667660967264284) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504365) (lf 103364830920736) (lf 33539064504365) (lf 33539064504365)) (lf 1585320401457348688) (lf 3162439)) (node (node (lf 8412526037914533249156) (lf 1135030259722092640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208974138999439392) (lf 738678304516898848) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 62129722712165) (lf 3391869))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 806229004821676040) (lf 6912598055) (lf 6912598055)) (node (lf 12953575585) (lf 7674638256163890004000) (lf 12953575585) (lf 12953575585)) (lf 68727060930661)) (node (node (lf 88520417976457) (lf 878297596391964716) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318390243469) (lf 1112496871106445348) (lf 97318390243469) (lf 97318390243469)) (lf 1695823) (lf 1040503)) (node (node (lf 101715631349897) (lf 126456924405862) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460773) (lf 8191237149027105013768) (lf 134702859460773) (lf 134702859460773)) (lf 123159665246360) (lf 3326211)) (node (node (lf 999903581552459926) (lf 8264898035527627112476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221977645) (lf 122056528871456) (lf 35738221977645) (lf 35738221977645)) (lf 123710025212065) (lf 3162443))) (node (node (node (lf 11074084997) (lf 13423370384) (lf 11074084997) (lf 11074084997)) (node (lf 10920688686960707141640) (lf 936847138179645452) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1859779) (lf 8117504229121800667168) (lf 1859779) (lf 1859779)) (lf 17114652847)) (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 1433767) (lf 990906279244038224) (lf 1433767) (lf 1433767)) (lf 123709085524113) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 85771571560476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 6936669403027247153164) (lf 1564839) (lf 1564839)) (lf 16846119067) (lf 3490073)) (node (node (lf 106113677893785) (lf 837755300651417628) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 129754184122416) (lf 103916399665325) (lf 103916399665325)) (lf 6913040483) (lf 3178845))) (node (node (node (lf 1122313) (lf 107212585173016) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 12616958003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399365) (lf 882802288686039088) (lf 14027399365) (lf 14027399365)) (lf 111830139851395718072385586)) (node (node (lf 954862087250788484) (lf 107214866874426) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318524526761) (lf 107761266884616) (lf 97318524526761) (lf 97318524526761)) (lf 14832804051) (lf 139105067049149)) (node (node (lf 10537361549) (lf 94567664582700) (lf 10537361549) (lf 10537361549)) (node (lf 12953526453) (lf 7231916387398939181068) (lf 12953526453) (lf 12953526453)) (lf 8265136760400524181660) (lf 3457321)) (node (node (lf 15235063971) (lf 1008892085954936860) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 120960238452816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443613413) (lf 3408231))) (node (node (node (lf 7379454317793297612932) (lf 1135014318951071772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 15838576691) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 8117504248913009967172) (lf 1794253) (lf 1794253)) (lf 8121131093)) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 6051252706886319079432) (lf 434227) (lf 434227)) (lf 12618104422856248672278) (lf 2089183)) (node (node (lf 8117414157133615939724) (lf 138548129792112) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107355) (lf 90170288537626) (lf 12685107355) (lf 12685107355)) (lf 140202699579551) (lf 3326269)) (node (node (lf 99517413499043) (lf 9298167914032467279916) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 8117414153830718210074) (lf 12819325087) (lf 12819325087)) (lf 15503794345) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 936847137911209992) (lf 11745419427) (lf 11745419427)) (node (lf 12953559217) (lf 7231970441589584003104) (lf 12953559217) (lf 12953559217)) (lf 13429788193594314408036)) (node (node (lf 114909770817677) (lf 109964250415148) (lf 114909770817677) (lf 114909770817677)) (node (lf 130304007577741) (lf 135801497763888) (lf 130304007577741) (lf 130304007577741)) (lf 14966989007) (lf 2023655)) (node (node (lf 1269787) (lf 139651063988336) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 84671790792716) (lf 516153) (lf 516153)) (lf 6241869907) (lf 3178761)) (node (node (lf 53330676293663) (lf 8264916049926136627228) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 107763145932836) (lf 68723839311901) (lf 68723839311901)) (lf 15101321425) (lf 3211601))) (node (node (node (lf 13221601413) (lf 125357412974692) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 12013748250) (lf 92919941079177) (lf 92919941079177)) (node (lf 178127595151426) (lf 8117360116132747804708) (lf 178127595151426) (lf 178127595151426)) (lf 17047339182)) (node (node (lf 1728659) (lf 1008913530995081268) (lf 1728659) (lf 1728659)) (node (lf 62125695688749) (lf 76974940848136) (lf 62125695688749) (lf 62125695688749)) (lf 1008921229322190992) (lf 68727731888189)) (node (node (lf 51129505521691) (lf 810734804009386014) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 6936696424625011425292) (lf 2023591) (lf 2023591)) (lf 53332555767837) (lf 3490077)) (node (node (lf 106113677861009) (lf 9298023790048298139676) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557138589) (lf 120958896275516) (lf 106115557138589) (lf 106115557138589)) (lf 1035953273856082082) (lf 3293533))) (node (node (node (lf 145138219294726) (lf 878297595318222876) (lf 145138219294726) (lf 145138219294726)) (node (lf 12550791331) (lf 13153894451) (lf 12550791331) (lf 12550791331)) (node (lf 1712329) (lf 8707746005082144538672) (lf 1712329) (lf 1712329)) (lf 2007219)) (node (node (lf 5838675991) (lf 1035935129564659776) (lf 5838675991) (lf 5838675991)) (node (lf 97318524493969) (lf 122054918258696) (lf 97318524493969) (lf 97318524493969)) (lf 14832804051) (lf 16980484317)) (node (node (lf 121506572230797) (lf 95667176210478) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526425) (lf 8117414146134136815628) (lf 12953526425) (lf 12953526425)) (lf 9298167940976408625308) (lf 3309873)) (node (node (lf 29140078370853) (lf 1026906485001322524) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 129757136912476) (lf 4362592287) (lf 4362592287)) (lf 16443547813) (lf 3178861))) (node (node (node (lf 221195) (lf 1026927928028200990) (lf 221195) (lf 221195)) (node (lf 59927477723149) (lf 846775146571595802) (lf 59927477723149) (lf 59927477723149)) (node (lf 119860593524930) (lf 8707863109667572662340) (lf 119860593524930) (lf 119860593524930)) (lf 8389566517)) (node (node (lf 1261038683667218440) (lf 1035945575126450262) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1482931) (lf 8117288043145546956808) (lf 1482931) (lf 1482931)) (lf 14430150857) (lf 17114587327)) (node (node (lf 86441664369572614550798358) (lf 6862900449926877265948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845856923) (lf 10335338522) (lf 16845856923) (lf 16845856923)) (lf 9371954918371161129118) (lf 3547567)) (node (node (lf 99517145063557) (lf 1008922878186094676) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 999883785980395546) (lf 17114325151) (lf 17114325151)) (lf 126459139653800) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 107212853870620) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 806229005090111500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953526433) (lf 7674728328156437577760) (lf 12953526433) (lf 12953526433)) (lf 13429788193594314358828)) (node (node (lf 114910844559497) (lf 1035935128222482476) (lf 114910844559497) (lf 114910844559497)) (node (lf 130304812884109) (lf 1112510066856788028) (lf 130304812884109) (lf 130304812884109)) (lf 62128917192783) (lf 206716307161144)) (node (node (lf 85232590957988797898440714) (lf 774704907478728732) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93696104730989123072213014) (lf 103363488743436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 14967087323) (lf 3178765)) (node (node (lf 53330676293657) (lf 7895990175650529263644) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919687724) (lf 122056797306916) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1843421) (lf 3342673))) (node (node (node (lf 1105927) (lf 13087408248) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 11006271524) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 882795691616272420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 202317723467824)) (node (node (lf 12147990681) (lf 107214464286772) (lf 12147990681) (lf 12147990681)) (node (lf 35737416605737) (lf 7231754255613330292744) (lf 35737416605737) (lf 35737416605737)) (lf 14430150867) (lf 14020088513050675216444)) (node (node (lf 33537319477261) (lf 1134993977180651550) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639449) (lf 8191075021639542636556) (lf 3825639449) (lf 3825639449)) (lf 12839366271999406669852) (lf 3293473)) (node (node (lf 8265006124671624773784) (lf 1135017067730141212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472861) (lf 114362363281476) (lf 139101174472861) (lf 139101174472861)) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 109964250284060) (lf 92918464454791) (lf 92918464454791)) (node (lf 12483657890) (lf 2023494) (lf 12483657890) (lf 12483657890)) (node (lf 647235) (lf 1062946276331012144) (lf 647235) (lf 647235)) (lf 2056403)) (node (node (lf 10268893319) (lf 117661167542358) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766673) (lf 6493947543058389352456) (lf 106114751766673) (lf 106114751766673)) (lf 1810645) (lf 139104127525053)) (node (node (lf 14832378013) (lf 105562780860480) (lf 14832378013) (lf 14832378013)) (node (lf 34638710399003) (lf 8191237151226128269324) (lf 34638710399003) (lf 34638710399003)) (lf 69825498701855) (lf 3506485)) (node (node (lf 10773132750418941878306) (lf 1144000075715706908) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4228243487) (lf 7231844337501482516506) (lf 4228243487) (lf 4228243487)) (lf 9003074083391570215076) (lf 3309933))) (node (node (node (lf 1206988891270258698) (lf 109964250382376) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906250925) (lf 1112492472791433248) (lf 15906250925) (lf 15906250925)) (node (lf 14027432077) (lf 8707863116264642429008) (lf 14027432077) (lf 14027432077)) (lf 16980549861)) (node (node (lf 88520954929289) (lf 123158389456992) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 7231862342004387381256) (lf 1482805) (lf 1482805)) (lf 14430052505) (lf 16980385985)) (node (node (lf 122606352326807) (lf 8264852999531353325596) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026797) (lf 129752707727386) (lf 35738222026797) (lf 35738222026797)) (lf 53332690051105) (lf 3260741)) (node (node (lf 6641602578041397330052) (lf 1135030264822464608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 6493992592248802672672) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8255283307) (lf 3539321)))) (node (node (node (node (lf 1597603) (lf 107214061830190) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 1112479277309526028) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 936836688792567840) (lf 565315) (lf 565315)) (lf 138554371768524)) (node (node (lf 936845489248239752) (lf 878307492130979886) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819243183) (lf 114361222430790) (lf 12819243183) (lf 12819243183)) (lf 184725470445649) (lf 8523833403)) (node (node (lf 837756402579759250) (lf 864776900026302492) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023609) (lf 120955675049996) (lf 2023609) (lf 2023609)) (lf 14967070931) (lf 3293453)) (node (node (lf 88521357631633) (lf 8264952078723155656732) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557187765) (lf 11811733552) (lf 106115557187765) (lf 106115557187765)) (lf 1843409) (lf 3424599))) (node (node (node (lf 4765048839) (lf 878296495538143256) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 11811577904) (lf 11342749833) (lf 11342749833)) (node (lf 12027736546106338197510) (lf 990882084149575716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007715)) (node (node (lf 14295670941) (lf 963877535123947578) (lf 14295670941) (lf 14295670941)) (node (lf 11215908654132681343016) (lf 87970057289736) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 64327672045637) (lf 16980599005)) (node (node (lf 10478164998020239958042) (lf 92368641327144) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8120705081) (lf 7674584201973245181964) (lf 8120705081) (lf 8120705081)) (lf 123709890863261) (lf 3309861)) (node (node (lf 2617548835) (lf 954848890963263516) (lf 2617548835) (lf 2617548835)) (node (lf 139100905906333) (lf 13959299142) (lf 139100905906333) (lf 139100905906333)) (lf 15906676963) (lf 3391845))) (node (node (node (lf 110512261177481) (lf 1008913529384468508) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 16577593424) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 936856480001867844) (lf 876635) (lf 876635)) (lf 9224480056518695862450)) (node (node (lf 10671546503) (lf 13423370352) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544912) (lf 7674539163777948139528) (lf 864788446912544912) (lf 864788446912544912)) (lf 14832804037) (lf 1720444884563509310)) (node (node (lf 12684861581) (lf 1135023663994601556) (lf 12684861581) (lf 12684861581)) (node (lf 11585104751532957909018) (lf 8117504218126684389388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 105785658228184424664121374) (lf 3506491)) (node (node (lf 10773348927599370633253) (lf 8264916051025648255006) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953575599) (lf 7231916395095520575514) (lf 12953575599) (lf 12953575599)) (lf 15504007335) (lf 3457393))) (node (node (node (lf 918820095555379332) (lf 1035935127954047016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992653) (lf 1112510064977739808) (lf 12684992653) (lf 12684992653)) (lf 15906611405) (lf 16443547829)) (node (node (lf 1319065) (lf 125357412712548) (lf 1319065) (lf 1319065)) (node (lf 103916265447589) (lf 8117360100739585015816) (lf 103916265447589) (lf 103916265447589)) (lf 15101141145) (lf 139654889996480)) (node (node (lf 855771900802187414) (lf 9371657643955939688476) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064504349) (lf 107762877497376) (lf 33539064504349) (lf 33539064504349)) (lf 12986944728738600452128) (lf 3211591)) (node (node (lf 8412526040113556504708) (lf 12013461574) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 8117306070738196004896) (lf 106115691421873) (lf 106115691421873)) (lf 68727060930667) (lf 3416479))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 1112473779482869768) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 8117360113933724549152) (lf 106115557171361) (lf 106115557171361)) (lf 62129722662957)) (node (node (lf 97316510998665) (lf 878300894926897196) (lf 97316510998665) (lf 97316510998665)) (node (lf 130304007577765) (lf 98417297113124) (lf 130304007577765) (lf 130304007577765)) (lf 5436465223) (lf 974951)) (node (node (lf 10805780617) (lf 1135033563021803622) (lf 10805780617) (lf 10805780617)) (node (lf 16443220149) (lf 8707745983091911983112) (lf 16443220149) (lf 16443220149)) (lf 123159531028632) (lf 3514795)) (node (node (lf 1318945) (lf 756690506821730332) (lf 1318945) (lf 1318945)) (node (lf 35738221977629) (lf 129753110380576) (lf 35738221977629) (lf 35738221977629)) (lf 15101321425) (lf 3195211))) (node (node (node (lf 13221568645) (lf 116561319952468) (lf 13221568645) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 990890333708189708) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1613893) (lf 8707854082677108604960) (lf 1613893) (lf 1613893)) (lf 17047535822)) (node (node (lf 1812127763) (lf 878304193998700596) (lf 1812127763) (lf 1812127763)) (node (lf 1564847) (lf 1062963873282097232) (lf 1564847) (lf 1564847)) (lf 1008921229322191048) (lf 16846119099)) (node (node (lf 1286173) (lf 85771571626012) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 8117261023746805940236) (lf 1564823) (lf 1564823)) (lf 1810525) (lf 3522841)) (node (node (lf 106113677893777) (lf 9297996768450533867548) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021045) (lf 107764756545596) (lf 139100906021045) (lf 139100906021045)) (lf 7181475939) (lf 3195229))) (node (node (node (lf 22541666164743) (lf 1135014318682636312) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745468579) (lf 12617932860) (lf 11745468579) (lf 11745468579)) (node (lf 1646789) (lf 7674728336952530599984) (lf 1646789) (lf 1646789)) (lf 2023669)) (node (node (lf 954862087519223940) (lf 1144021520219095098) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751783085) (lf 9127378952) (lf 106114751783085) (lf 106114751783085)) (lf 14295916741) (lf 16980549869)) (node (node (lf 12684861595) (lf 1135001673762045996) (lf 12684861595) (lf 12684861595)) (node (lf 12416622761) (lf 8117360102938608271372) (lf 12416622761) (lf 12416622761)) (lf 9298167940976811344028) (lf 3506473)) (node (node (lf 1368227) (lf 1008892086491807772) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 122059750096976) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3424615))) (node (node (node (lf 7379454317793767399558) (lf 878296495940796446) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 15839158380) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695939) (lf 8191291225207982391364) (lf 1695939) (lf 1695939)) (lf 8121131061)) (node (node (lf 18143619768329) (lf 1035944475614822484) (lf 18143619768329) (lf 18143619768329)) (node (lf 483379) (lf 6493974564656153624584) (lf 483379) (lf 483379)) (lf 14967038163) (lf 2089151)) (node (node (lf 1302559) (lf 9297861658262689251352) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 96767358402586) (lf 16845873339) (lf 16845873339)) (lf 9371954918371161194702) (lf 3350935)) (node (node (lf 99517413531813) (lf 94566053969964) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 882790194058133530) (lf 17114325179) (lf 17114325179)) (lf 15369576617) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 13423370251) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1112503466297262088) (lf 15503515811) (lf 15503515811)) (node (lf 12953559201) (lf 846764695573987360) (lf 12953559201) (lf 12953559201)) (lf 13429734148749317144620)) (node (node (lf 114910844559501) (lf 954870334929666092) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915460010125) (lf 990890336124108848) (lf 103915460010125) (lf 103915460010125)) (lf 1712335) (lf 2023639)) (node (node (lf 32437673631771) (lf 138551552344184) (lf 32437673631771) (lf 32437673631771)) (node (lf 466983) (lf 87970325725196) (lf 466983) (lf 466983)) (lf 8255152219) (lf 3211529)) (node (node (lf 35736342732825) (lf 774704905331245084) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810925) (lf 11006427172) (lf 68723570810925) (lf 68723570810925)) (lf 123710025113761) (lf 3244369))) (node (node (node (lf 1351813) (lf 126456924602470) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 16577151002) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172896167502018) (lf 8707655926492527198244) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129722499121)) (node (node (lf 10403111059) (lf 1026927929504596020) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 5903588682303826657288) (lf 35737416622121) (lf 35737416622121)) (lf 1008921229322158224) (lf 68726792364093)) (node (node (lf 33537051025421) (lf 954849992085504030) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023575) (lf 7231844329804901122060) (lf 2023575) (lf 2023575)) (lf 68725987057693) (lf 3490079)) (node (node (lf 123708011454617) (lf 954873082634993692) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472885) (lf 122058407919676) (lf 139101174472885) (lf 139101174472885)) (lf 1876069) (lf 3342685))) (node (node (node (lf 1188972293469052934) (lf 878300893853155356) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 102266259734690) (lf 13154803780) (lf 102266259734690) (lf 102266259734690)) (node (lf 14027399305) (lf 936845484885590064) (lf 14027399305) (lf 14027399305)) (lf 2056439)) (node (node (lf 5838725143) (lf 107215269527616) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783057) (lf 129751499767816) (lf 106114751783057) (lf 106114751783057)) (lf 14295916741) (lf 16980484285)) (node (node (lf 121508719730843) (lf 864790094165835828) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 882782497476739084) (lf 12416524441) (lf 12416524441)) (lf 1826911) (lf 3326257)) (node (node (lf 55528357437477) (lf 9298185919634883772444) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 129757271130206) (lf 8523358271) (lf 8523358271)) (lf 15369543845) (lf 3195245))) (node (node (node (lf 1155085) (lf 107212987826206) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 98416626024474) (lf 11879686309) (lf 11879686309)) (node (lf 14027432133) (lf 990906273405468742) (lf 14027432133) (lf 14027432133)) (lf 7852564565)) (node (node (lf 10805780631) (lf 117660831318102) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 8191075019440519381000) (lf 1532083) (lf 1532083)) (lf 14430150809) (lf 17114833121)) (node (node (lf 88521357615255) (lf 7084261378811794538524) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 114359544709146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9371954918370892693662) (lf 3178821)) (node (node (lf 125906229469349) (lf 1135023667752697940) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 8117504225823265783834) (lf 1581121) (lf 1581121)) (lf 15436677288) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 107212988088350) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1112473779751305228) (lf 1384489) (lf 1384489)) (node (lf 12953460897) (lf 8117450185926272122912) (lf 12953460897) (lf 12953460897)) (lf 139104127590605)) (node (node (lf 114910844690577) (lf 107213927350316) (lf 114910844690577) (lf 114910844690577)) (node (lf 8707709976289488437388) (lf 936856486645727300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 184724396580942) (lf 2056315)) (node (node (lf 85232590957989897410068490) (lf 783712106733486108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515699) (lf 107761535320076) (lf 1515699) (lf 1515699)) (lf 14832853203) (lf 3195149)) (node (node (lf 10625612834976808796184) (lf 8412499009715336232988) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899919622172) (lf 129753378816036) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15101304993) (lf 3391829))) (node (node (node (lf 1543577607) (lf 138551552508028) (lf 1543577607) (lf 1543577607)) (node (lf 11879653541) (lf 12013830180) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 7674728330355460833316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1657386792527724592)) (node (node (lf 14295474329) (lf 1135014320561684532) (lf 14295474329) (lf 14295474329)) (node (lf 62125695672361) (lf 8117197971152999383048) (lf 62125695672361) (lf 62125695672361)) (lf 8043744303020015894674) (lf 14020088513050138345532)) (node (node (lf 51129505521677) (lf 774711504548495400) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 8707583855704349605900) (lf 8120639541) (lf 8120639541)) (lf 12839492374438441861148) (lf 3326241)) (node (node (lf 8265006124671624741008) (lf 8265096193911231774748) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103915996946589) (lf 120959433146436) (lf 103915996946589) (lf 103915996946589)) (lf 13134604257418382426180) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 954870333855924252) (lf 92918464454789) (lf 92918464454789)) (node (lf 12483674274) (lf 13959299123) (lf 12483674274) (lf 12483674274)) (node (lf 745551) (lf 8707800048277673082928) (lf 745551) (lf 745551)) (lf 2056371)) (node (node (lf 14429659287) (lf 123158725681248) (lf 14429659287) (lf 14429659287)) (node (lf 106114751733905) (lf 6936669400828223897608) (lf 106114751733905) (lf 106114751733905)) (lf 16443416773) (lf 9335178535360133824700)) (node (node (lf 103914654638221) (lf 1135012668878323776) (lf 103914654638221) (lf 103914654638221)) (node (lf 67624059232283) (lf 8707745985290935238668) (lf 67624059232283) (lf 67624059232283)) (lf 69825364418591) (lf 3359031)) (node (node (lf 10773348923201055662114) (lf 1134992876326813724) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8523341871) (lf 7674566195271317061658) (lf 8523341871) (lf 8523341871)) (lf 1892455) (lf 3342701))) (node (node (node (lf 1206988891270258698) (lf 954870334661230632) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12684992677) (lf 1112496870838009888) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 8707863122861712195676) (lf 14832738501) (lf 14832738501)) (lf 16980549845)) (node (node (lf 10268893321) (lf 1135030259721961483) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 7674584199774221926408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101239497) (lf 17047716064)) (node (node (lf 122608365609119) (lf 711654510547943452) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026781) (lf 90170691190816) (lf 35738222026781) (lf 35738222026781)) (lf 53332689952801) (lf 3293509)) (node (node (lf 8412526040113757855906) (lf 138551887888496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779502624) (lf 6936714450018637217824) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1630370142566047842) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 107214464483380) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833158153) (lf 806241099718197260) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 990879885126320160) (lf 581699) (lf 581699)) (lf 138554371768492)) (node (node (lf 936845490254913676) (lf 109964250431534) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1450159) (lf 120958292295750) (lf 1450159) (lf 1450159)) (lf 123709085573265) (lf 17114833147)) (node (node (lf 981871590655615122) (lf 109961632940060) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564851) (lf 122055186694156) (lf 1564851) (lf 1564851)) (lf 16846151899) (lf 3326221)) (node (node (lf 106113677910173) (lf 8264979100320919928860) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187757) (lf 114361021104176) (lf 106115557187757) (lf 106115557187757)) (lf 15101206689) (lf 3473751))) (node (node (node (lf 10134560903) (lf 878300893584719896) (lf 10134560903) (lf 10134560903)) (node (lf 12416589993) (lf 12013928496) (lf 12416589993) (lf 12416589993)) (node (lf 12027736550504384708614) (lf 1062939679261245476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1007699)) (node (node (lf 810733705035399300) (lf 1008913531397734458) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11216124826914795126824) (lf 90169080578056) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1531287651155091538) (lf 16980598973)) (node (node (lf 10805813403) (lf 810742500590780460) (lf 10805813403) (lf 10805813403)) (node (lf 3825541145) (lf 8117306059743079727116) (lf 3825541145) (lf 3825541145)) (lf 139103322218653) (lf 3375401)) (node (node (lf 6644080675) (lf 9371900838335818137628) (lf 6644080675) (lf 6644080675)) (node (lf 7084401006900703232156) (lf 14764703814) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15369789637) (lf 3457381))) (node (node (node (lf 6198790635083801870468) (lf 1026927927893983260) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 14765416540) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063621130) (lf 990899676335620164) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2007157)) (node (node (lf 14429708439) (lf 13423370360) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912512144) (lf 8117261021547782684680) (lf 864788446912512144) (lf 864788446912512144)) (lf 1761367) (lf 14093884496544902398014)) (node (node (lf 14832345229) (lf 123154966904928) (lf 14832345229) (lf 14832345229)) (node (lf 12819341499) (lf 8707800028486463782924) (lf 12819341499) (lf 12819341499)) (lf 140202833862871) (lf 3522875)) (node (node (lf 95119098552483) (lf 774706004842872862) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 8117360110635189665818) (lf 12953575583) (lf 12953575583)) (lf 1892519) (lf 3482023))) (node (node (node (lf 918828891648401540) (lf 107213658914856) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906349229) (lf 1112511164489383968) (lf 15906349229) (lf 15906349229)) (lf 14832738445) (lf 16443416757)) (node (node (lf 12416393353) (lf 125357412778084) (lf 12416393353) (lf 12416393353)) (node (lf 12685090997) (lf 8707655911099364409352) (lf 12685090997) (lf 12685090997)) (lf 123159665344712) (lf 17047486656)) (node (node (lf 999887088878043286) (lf 6420223628153316507676) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723570860085) (lf 10737991712) (lf 68723570860085) (lf 68723570860085)) (lf 1585320401457250336) (lf 3227975)) (node (node (lf 8412526040113757855876) (lf 806221308240166920) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575613) (lf 8191093047033168429088) (lf 12953575613) (lf 12953575613)) (lf 62129722712109) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p25842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c6388c3f08ea1d820c0c08916fe04e409583f1024e06043b94761805635f2254c4250cb9060622c8bc316da06045df40898112098c5e140898ee611540448c1d07e22cc414c848508b2115c5de8bc30ec211d430887d30fb21eac2288caf09522efc2b88536983b02243b98455183a355c23a8c1f0fa502263b9845516fe0fc45de808916620a643b04d89803202fa6c3c27919991d8622c8bc3158e18443e787d30ff21f643a4876105860e5c10e8353171e09e46c2c1c3049d2cc61f8845905821d243fc87cf0c222f0a3b9ccc50ee62cc46bcc13516311dce66282a908b21dcc1f88d850ff21d2416082991b0e18443e987d90ec235e26c3cb5b1ab61c743da87631af335e41cb4d8588b611643e787170c2201d45ad4d81869a1062646c45b19190e5614c83ef0581060630880290156146c3e981230fb20d4c3b0839505ea06026b8c00d024535be23f814d0a3635d260fc7d90f56121422b84ad0ae2166429b8c1e9663308c6978b309acf00ac0e18d669ac71f643b04cc584c609845ad477388b6355c6468b308e3f1d9c38f445588b2358c6b88bc3175218443ea87b50e3a1f4c3ec87ab0fa21f9c3b987cf0ff21c3c3e687f70e5212245e084551ade2dfc0b98b6d1b022c646c2812702662efc2c2851508fe33142a28bb3097210aa6c2c489178205cc5b6816708b6115c08880a5000205440148d7f177e14e46c284b9158e03e40604d8588ae14e46c1c4b9018203940254d8188b604bc03a4d6f8fa61f643d58d6f177e1f543da871d1ab62c642448d7f1781356e22d8d5a9aff145423f815f0b0635d26bec279010535ee370862c8e671f643994d7986a6352612b8d4904a535de3fc87a69aeb13542a24d719ac61224242845917862f045d48d550dca18445df87cf0fa61fe43ec87490f5635bc5bf8591090a35c416083ef0dfd35be22b8d6e9ae70b046b8c2990c5935be2bc8d609adb1f4c6b5cca70a6d35a62428d549acf09e40fa4d658b1215b26aac5150dca35526b1cbc304c62ea26b0c1390a6d357e210847b005a173c2194cc9815633226aec35304ad356e09a80749ab302ac290811e9aaf11646118c0f04c618426aac5810ad934be22c8d2e9aa711942308d518d1e1a2c2b34d4f80e21c5438b87f70ff21ca4387811100020132090c365024135360d185069a9703041d680c49a93070c14b4d478386095a6a2c6e50ad9350e35f86cb0cb935060e181f89a5f34bc0394d3f89122f0269ec4d9018134ee35587009a731abc136813b0c22323664680749a6f34843d64d35880a10541984d3388c634c617982f1003d34be64686109a5b08740ea4d2b8f6a1d32694c6e50acd349e24080829a4b090c07f80649a0f00c423b8d069a4711f423641e9840607a2690c7b50fa9347e23d80828adf00cc21a456b8ade11a42b54d1d8d321b6e34286da9a372cac0988c069a330c6c18c81848f131e2422f4d178ee21e3268ac073092e344e38f87670f2934460398ce78e320134388c7e70e21200667388009a1f1fe43e74bdf826e2f7a1adc2e7021e0d6a686c2e706b5342e18d831902f9200e40188009a13340c03947718ff21dc2683c4d108613416038842b1a071c7c3b387789a031a1c0f44cff820201823adc8030eb533f62d285b695a304c45684cfb8b7a19723e4c7c905f133e62ed865c99ef11342534cf5820e0182679c107036933c6262865c99b71a0c19b8cda99df03f405f4ced87d618aa675c0bb0a891e66341866507ce1a4c673879885f30b9417c4ce98ffa1e5a076cce301d9339e40187e899c30d043418ce08453337c11447458fbe1d12672c7690fdb1fbc3f64ce38e0e1fca670c2290d26337e3a287df0fe133761a0868305ca199c0e68cdb8d260bdc3e4c7530fd5060626a80c682ff05fc19381808ed71fe439847098e121daa3cfc79f0fbe1f223f0c7fd0e451c2e38587e10c891d4e3fe87528eaf1c2c3ab83148e871fbc3a147c390061f0a3eec7df0fb9195e32b83308e4b038c19847078e0e1c9266cc2ef0d161a9432e430b85da0c2a66bc10100c9335634d835985ce0d62669c7c310061c8239fc7c310061cfa668c8030f31333e2cb80fd02aa06e2666c1c304a1332e0e082149993146c08f4cc78cee1b5a662c155198713742a24cc182e632fe055811e997b00b403e4c8b8056322a65dc151197300a403e4cb78dce1bfa65ac41308060cc2659c7d119631f9c3b94caf88fe00a40af807c991300b46444cad805a11ec03f4cab853e18aa381c0730e321c0c3b9842c99531c6c653c7d90f55329620e85b50859328e0e4865c99430a043104c9f81f202fa64ec7770e7b1ed439e43618a3a19720b8c36102e2047264bc52108d912c6258807380d601ca047c08f192d326e10e8c998076013264bc2731915325627286450f361ff43f1477b8fee1dea3a8c3150ea2200c3ab4c93847a018a648c473091e12aa07ac0f50661323e3fb8728991b1f543da871c991711d403f44b183ae1c643f3873a895f12bc23084b08f731eec3dc43e789661392105c68d04160cc20f8c3e70d4a0dba0f1c1e303e2007a644c47b0865321e1e6818d07f1321627580d70a0d320e2d285b899030b4c63fc079052d31f619982e503a60e1417b4c7b847e08c41984c7986660dcc1f941e98b4a17620efc1df03d2007a348c6830d21) (q (ReplayFast.packedGroup 6 0x170c2e9865c99ef175c2f44411805e36e2003cc8f0a2204540038704880310042084cdb8dca189a26ec47709b93216132807281f703bc07d833098f31704598c5db0b591ff605580c0842b177c10a47fb847a01923fcc06b1a091fde3478c848fcf121c6b947e5890e12623f1c66719b51c0e20e87028fbf167467b47cb804634923dfc49116611eee2488d448d1312446be41e98d0e07a22ecc6870bb110ae20e842a88531074214442d883a10b21aec2e706b9139634484e487cf1a241f346958d061a52349c6830d251b7634286dc8dbf1a1436f4441883e110208bc06d022d04560368114822701b40894439883e10e221fc41f087d10f620f843c822301b408842f785ca0bda17dc2e505f510ee20f843a8edb0f2463c407180d601c203bc06b00ed1d9e2488d548ebf1db43af47278eda1c9a004c76700111d963b3876488bf1fe422f47398ff21ce23d0c7bb0f411cb63dd872c8f7b1f7c3df47b58ffa1f8a2fbc7fd0bed1ec63fe87fa8f0f1ff43de47638f6a1d8a3bfc7e70efd1c163fb87048f0b1fdc3d846458fca19122fbc7cb0bed117e3c3845e8e0b1e1422f40098e0a00226dfc3d71a3915be210856e896f108c25b4431884210c263ec67118f916b621285ac885f10842174437884210da21ac421086910ce210843289d71a3c2754d078842341a6dec27b199932262108c888497006412581229b7709bc6664db9866203ec18080be9b6f1dc43874cc384de07e25ecc5971985146628c8bd8998711dc6614db588c211a42a24db381ca14026d8c5bf0b9619726d7c4770842134421b4dad8842111c6834411882235d2034c09108a601a2381c26b0b6a1c0a6d5c6a304a935d601f8d749b53100415182de9b4f175c2f64d7380d635ca6bac04106611cfe39f82228c1f32cc30747138ece1c4a6b9c4990f1a1c5c0384069820e0904033c067001601a26b6c42108ee134401984309ab30a7c1284d2d88ae32363578536984b113428241ff84760cc20fbc1ff001e07da608c6750dad2fbe20c834d868a0d3405f4be5868e02fa5ecc5170cb92f5e229806097a7090c19847598ace140428f8cc6862b0c543b687588e571fe43954b4d969a04cc09c8bd6969b30940958bee964f0d2c20c4b258992136c32e47a783361dae3b587a69647108423784308fdf1fbc5968b25025a2d323f7c7ef025204dc5f247ef982204c45e947d98e1e1c5e3fc87168fab166425347d38b0e129a3e8c4b90a0d07c617781f08f9f068437f47ab8f561f643ba47cd8d5e18423a6c5a31b390dbe17783e506dd1cee39d8135025604e4593473b8e7604ec0998b228e772ccc0978bd88e53116422b86af1ad9116e177836e82e70bd4062408987e20b0203ac089090e2eac3ea80890916121c5e38bc90f9e05cc5b78075024e04bc0998b1b178a11fc2c285151ae901d6243848b178e05cc5b7816704c6116c22c845700ea1d345e286af0c221f343e887d30fee1f9c3ec87290e761eac08981110a720d4c05280050972054401480c701820bd407c8d69159234b45c8474d890e122c5e38d7f00eb05cc5b7816704c6116458d8c8d0c221b94242845b08ae01d438e87150f6a1fdc3a6872902260de46b947cf8112121c2458bc7090a1f3c0938d55178a04cc6ac8b6e8f9f02242438bc904c6122c5e387d5090a116422b87ef163635545e286af0c221f3c3e987f90fb21d243d585371b52369c2b88d7982a235e2656c279195936a62908d449b4f121c0428ac909162f1c24286e51a8a147c3168a5905320afc10e82a717220dbc6b4c2791a73070c12a47ef88b611646b48d3917891f1e3f787c68e9f1d9c3a74da18b221dca60ec4b50cb91f5604487d5183935b66b68610983b121c5d547e38fc619123eac0890916121c5e380890faa121c5e447d58faa022460e8da09b4b00a40a280ab018d30761f88263090e121422c8bc50d5e18443e787f90e9230726d1c5d70bd53686044848717011cbe3dd872e8fab16543ea4d5b8842112c68347d58112121c5e480890916121c3ea8d7f178d1f5622c82631b4218443ea87b50e3a02242438b1b1ab62e026d0c6ab0112122c2438d93178d367e598862702ea084c69a408981122ea26c8c6eb0cb91bee6bb878c872b0e54316408981121bec6c84d9d889a12ba6cdc46f1b391bee37d85931b361bea6cec443094d137626e8421006210da6cdc471090a33da3cec7ef0f39366627685689b2f070c0fd4d958d56363637285890ded1bee04486fb1b2135963728d648df71bec044847f0d56057c2ca8d8c8e6f1d9c39b4d938dca1bda37dc0890df636465e186af177d1f861f881988df702243f086fb0d56166c0aa8d8d89aa153237dcc8b0fc21bec2328485163235140b98b6d025e05544924d7981fa06ca37dc58508ca022435584851a8a1b940d086fa998b0d1420c47e18fc2322e69f8bbc8fc31f846bc8b7e8fc33314242845b16fe2c641f880750dca1c743da874d1ae51e5e3f08796811302245d44c3f82be1d8222ac2651a5d060628f846c81131154044818104b2096c1318cc518e230fc0468c8a830302240c08d8d1b1f11d40468cba9b1b11545de4d8b8392095a6a2c5911a8935f6376856c9aaf168c60fc451095d3076160829916631b9431647738dca1bfa0c0cbc31a5e2c62044c4550ee60224093818104b6) (ReplayFast.packedGroup 6 0x12a068c0d501a2007a7a1c6d1052d3d0615282a706613cfe0ad8f3d8da2151a79dc5bf0bb616b279cc7170f1a126279bc33501963baa64ec42d193a077279ac5bd0a313cce347850081b7036c00f4c4389aa151a614c26d04d630a2619cc331886099c6174c3384c209746194f3184b62d0a797c6d10e013cb61f483e504ad2ce6132825f04c62ce2748c6671d213cae3f687da9e53114c2824f279a1210aa792c4691e471a3434586269e431194041800f04a93c7e01780be9e3b02a405f4ea9805e030c06082ed1d513c6e6ba80649e33122c5e74f17891610e278ac48f094d3c4e317849a9e23008404280609e1f32a429a4f0d8a16122422f454d8e321c5c658878d0856125c25c85710a8f151c232854c9d1700847454f0b850209523d5c7ab0a711d963b287ae9e1310ac3d585349e0f120465c4f0581fe0bfc05f4f0388ca0d94091801904a93c0601d843a9dff345c2154efd826201c277dc0ab1df30d940914e8b89023a2a77bc6630d21083600f8d31041a0cc2350c6a108d93bd61eb86da9de7199c349445b87b6116a778c66b0a621ad2777c66b06763bb61c482f89dd719940758ce30d253ba633c86a308b60c641f18dbd06153b9e3328ed086df04641b743f5867a1a4c67283f49dcb16842804ee388b21e3c24c4ee18c5e1f9276fc473094d3b5e38c87171962329476b842c9dbb1454248846c8f3b09ac0394219892e0864066879c9db71dfc3f24ed9850a020a75dc5951d751f1e35586228f3b15cc31987db0f8e1e742ec864109c93b5e01d870f0efa012c026843d067e39b2286c03b0a161432747ce8f197d1d0611187410b711e6e01d841d0e1e1df43c6804b0876125c0738577032201c43fc87190f3632c4337842c9da7165c7694ed58a361512769c4170d9a1c023a0c7870e813b463498ce507e5160e2c18d289d9f00a40af80829d9b051465f4ecb9d8e3b266898ebe9d8f04dc0384ec59d7a125a694c4911a51330609f8cc09c5b17247164ec38b9e1372760c5c709b93afe2bc84969d7b1c4c3ca4ebb8d9a150a3bfc77f0f1d3ae637d853a9d6f344c0394eb58a22117a759c01300c93ac629081829d5f11ec6eb4ead89921972755c77108553a4e33e8e9283bf08e411681df1d5302a41984ea7885a1ddc3bc873d0e26075c752c00300992f5e0808bd69d471a8c22d4c898b8e111c6444e1f8902387a750cc9d03ad3a7e389804c9d3b1dc4705842c9d3716242804e99993616d46e94e95805211ec6ec4d838b6a10a2287cd8308551436287850d0876012c0668e949d2f01e40604e95885610b421d843d097a169464a4e9383e60c2a6ecc4471bb13a4619b86928c8b1ee43224e8f87ca048a743ce8701053a363d886b29d17021c744c28d00fd3a1e13980a09d0b09cc0414e83805a11ec043827300fd3a06016847b09a2111c2184d259a4a1fe273fc47d0c41397e17a81d497a708cc5e9410b8216397a722ce4500ed38de0e18e36820b15d40824e7d829239ee05581229cf31c7c03941db85ea076a73bc5d70bdd39d60b48513022139ce245879a9ce307a4737c43d087e122c2724e6d84061cfc0f4479b8966139425f8ce90f3539ae23c8dd69cd3090c2f84e6781fe35d2732c01503f5398e08180f381e60cc2730c5c7085d335e0118cd69cbf03c41984e5d8156008c26a81010181396e27384b69987070c6614e599c8a01c272ac4811ca9395e24082930056020a72ac28101050206240808b051a0202729c25d00e5394614c82568b5b07242d64e4f8b2e1b342a4429b85360942726c0bf0cfe0302725c6a306dd392626a80c29c8f01cc722cd030859390e05f80c10cfe0c2a720c6cd0c4538fe35585329c7b1dfc3d44e3b8b5e10b23d9c45f0f650db6292836d024534f60188d3c9c7309d43104e27803207e2064ce271931030e064800d018538de13d81f89c6b09d41284109821206e2719c5230cb938c62d282030bb219bc717c7c50f0e16e2716c287046e38ae01781f900320302712ce2500e138a612e8c9b1c4f1f640394e038ee21c4470180729c4b1c64388804a9c4709ec3104daf806617446d74e21890200840428e1f850201fa70ec27504820b6a700c27b038608f47004e1b84ea37d270cc6c70cb9385e23e86cd0c39385638b80769c27168438044378066174421b4cfb8b8a33ea708c4610c41383e28c846c9c1b116c35186229c1716bc3104db79b6e10aa263c4c709ae1972704c51102290416285853481eb041407a4e078e3e01c2702c43b08561dec3b74e039932073c2164e01804a17240fc4dff8b9218826fec3e308b5375e01384d91bad37ee38b80709bf309646fa4df78ef61c326fac4790b8e18826f9c1a10ee537c6015828500f537be07e8ded8b42141a6f5c6a706dd37a619880dd81b2037400f4de7811637961398ddd001e01ea6f1c01300c137860428cba9bbf0fbc0da4ddd84e635626edc4330862131c33d85bf0cb9325e2488c969bb313642184dd7889210c26eac21d0099374e6db842c9b9f00ac6e74dd19aea017a6e7c27900f5373620b82851b9708dc1704cbd88f632f263cc1c518f1372626f8dc78b4214126e2c29f0c59370e2b88dc1820e36e622985069afb1ed43e24d738bae137c2204d558a22044a6a2c75f1019349625c80c08c231844682c45d0a6d174e09f87fc8b87))) (q (q (ReplayFast.packedGroup 6 0x45a289c06d0a25156e07f90708a27144c3d9855a8ff7009422987faa1070f7c1d88418a103121c2448c52a0fb0a3c83e507f85e60bb406250798dca41e283ec15d00f541ee66f8694a0f3162437f5077804603c405480c0a0eb137c281422d847208b41985073828e048a838c3011e3d02261318088a003114c8004ee383863b8a837c23d20db114c66b506b81e202a40714ee384ee3e5a6aec1691ab9183e65285b504be32c4771860ea0c3009411c90609ebb09dc7ae4f4b86063d2a6aec12b0fc11f3613187cc822f357408b45358a2214d2834c0a9015a13aa61fc47f187d14d60968534829b11fc0a64215838e0852790c2330bbe17ba0ffc28f1f2d049611781fe815f02bc0924ccb8bbe332a6b8cd210c25156e0b485130ab5052e13e836502963c0c7908d710105419e05581450181419605581471e3d418e2908fea9bd716546f55061860207d282fc3df083141760a28fe48ed704e42ba8f810ed61f8273ec51b1cf9389e0068e26a0b70bb417881fca0b33fac0b243c588160f1282bc4650c45415636a861ea0a73adc24c45618ac21594280505185163ef2827c47d1c1d041609b8104a09b1184311504ba0363fb2824c0e5042e01425f8c5110a162fc2823c513208b05a408950438a6e115c24b504185e60bbc0914bd197fa04c45e8503f8b3a129a81ec51b1df540ee0558147005e0c0c0634dfd84aa37f4128503989723aea7c7c5771f1d40de3c68f909ebb00bc1818f5ca01b3c0c8065035802200740fa50338cfa0c2a2a5c4c50a9540c634780df066140be34685eaa05b178c16c502b826a396268bc42d1a2e3fe2806c0ab028e4032814c30303ed3b9e19e8ee69bb7111c6ed400780da001a768c2bb1da1409e2438ebe9dd70d0c7754cdb8922336a803c26d200d3ee62c88fb8a04b198c3494c2984ca30a2782c0231e091f8e17287e2a00709fc80141c1804a07027e4c3d31f911f4e24687d29eff09dc7bf4f3f8b363cfa6ecc0311bb13ba61d38ee89cb7147472d460f8c1e10b2767c47f1d9d3f3e1d78fce9ed300b47b45023a0361262810c091203f102c170501d8b5e385a80dcd170859406623e8e40a02f114c2f84e5d829239727fdc48d0b1e3fea7dec47d1f79405611e8066828702ac0a1840b027e0d941388fe504aa0efc129816f002a003c17f820c97af008c5eb5013853e0b72808c0fb017d403e14f8f8699db33b431345858b0a1512806cefb06ca188c310836d0a46095433a8ca29f2f00bc7cb500b89b210da804c41d0ff1347e0168d1e99930524664500785ce0b9409d86af0731401601d804a82e3121c7be4143828605c2801c35f04a533d60118cf4a003042c0324fff9f4a344c7db47fd89721ff27fec01d04a115766a2855c9ff711cc25647d98fb20142059c0b3003d3fe62448573092d3fde25c8f269fdb12247f64dff8a1614da143c2871bfd12a621184a89feb111c6af4ff3843a3e7a7f8c41f0a16122c3824cc18a4233027f7c5d71ef93b5628585388f2314d42448ca70f2110de23c84369bd711fc76a411b823637aa750cea108593fb62bb84969fd702ac0924fe98886341a74fce9f0ef13f9e24684ac9a8b0f4c34e83591a8a1b6a7f2c0ab02393f8e27485688fdf0a7c6dd46718ce20be239dc73b0fdd3f861a086929fbf0d0c7a44fdd86821a527e2c3d31f893f6e06f81849fb303340754cd58eb633527ebc7dd0c653b4619c86671da13f5633086929fa708041114fd18cda0be27e7c3451f9b19e41854fcb8d321b7a402c8050ea60bda35ac6930d6a1ec43f54d038f3a340c6c143f58cc20fd27e4c69d0dbd3f1e2d78e589f8b1a742aa86de9f8708f404c4d639ac61c6a7e0c6cf0c453efe3a182229f7b1b543114fbb9056007a67fc02319fd3ee637481770ad93ede09b80769f6b009417e823903e9316e62d826116ad3ece13e8162829b05340414fb188a62c1a77cc51b1df13ebe26a85068243146c0a781209f5b029c06581109df7051c77d4039806e00e27d5c6d11f293ea617e823b03e93e9e0a28cb89f4b15e424d4fa381ca066a37dc6fb0a6d3e8608080669f3f1f9475e8c989f3b02bc0b7811e9f3709f40ab807a9f3304e43f04f97860607d2666c277199935962488d649f2b054c20783c4838308b40e081f49f2732a403b4f918ae63e3e244849a8f37121c3cd4f8d88ca18827c5c02708690c5617383d106293e261ec86dc9f0f0d9412944ab88e612aa7c2c27b1a713e0e2e4848105261882182c3050cb938361288255053a38327c0c1390aea142c6464d7d8b4a17d46be8d008fab11c43ea4f7f83860d9412a4f7d807610f27bdc4710fbd3de62c38d9c9eef16742574f758b92187a7b9c59d0a0d381e29b8e070f5d1f4e23987d29ee31b3c30f4f0f9e1e01da7b7c5151d7711f475d4f6d866a03aa7b5c0cf07cd130e295866b09853da623d84309dab053476a4f6789be36ca762cec500953d962278f638202141a01cc0390ead3d8600c800f01893d7e1118cdf0d253d760e181fc9eb7365c14b4ef385f61d4c7794f59896612fa779c7eb1de53d5e0e68c388f231e4424b4f55859e09427a9c1cf03a20e6a732c00b1cc93d4601780c5003207ea7a7c27900fd3d3613380769e9705840614f498cca1a4a0b1c47f02c6020a7a3cc3316913d1636487009ba707c431640d59ba6) (ReplayFast.packedGroup 6 0x2f0c12981c7039239b41af83c282873ba412c85af00de026c0a1841d0ff212e40a980e7223a446c30f5011959e400e64c8bc29dd3415412c806f013616bc073814302a6102c87a86c50c3e400c0988a2f1dd1400e0a9840b21ea2984774c29f1ab2094c8018019001e071c7749010a0ab09642d7905501ce44721e1c0fb085612e41e1511d959e2f245cb8cab039e2f0c2eb8c99090e37dc7be414382863e1c34682cd0bd5446e07e8fa181863ba412a80191f4144565b2813117251b165358bcd028604c45ba43c381860c1c87a86c507860d9c32e911504a11b1606183070d8a0e9c32e824f222b02b47d0c00f0181399e0318e6700cd1a260bd868893ef0f8431642a388a63e82073c7ef13ee391c2d7911501cd0a8615082a2a233356414f821504a63d8416c83db218943e62b884531ec527de4fb90f8a22f391c2d791158482405a889c40d0e01442617682f103e9372e2068dca9df3113c7d04af98d1a17ba579c09508a209047d042a385460cc2572cd131d8d27de07389b38482103488242dd829e3be2073c7ef05ba039c88489b300ee1c646588ca5157d26ce8848d25026a1c0c5728af285bb442416e40e7a212039c692825904d609b45798ae51cb2181c305829f089a26cc4fb83a904a52b965728129026e2b4c81e8af8a22311347bb510b8b0e12ba862c2ed2189442607391092215443e14f8256a21701cc38c87111e4e12e472385af2093113482451098fde039c884870321f2442c72c85af221e00ec5c7510fa21601c438c8711009a085c886c44d0be1442e094813716ca40f45c951098fde1c0c6928b76a20f162469450f18dca371276bc2830f190b6e13882da9c771dec38a42dd9a4a1c0c57242db881a0b62073c2dd01ce3494037809b053e1c0c57b823721e1039e16e806f1a4a026c14f80e685071dc471d40e79a4a2e0486f823705b6391c79380730b5e16cc25c871d0e2a1c643b1877b0e222ef401d804b01ce0a0c7a88bab05ea04d416f85eb07de175c1cd8f7d087e1abc73942db846e096416d42dd9a4a0b7414f806f01362af476b80730e2e1e347f687bf15993b5e3819107157d0b7614f806f1a4a026c15482dd00e61c5c76b878d16fe3fb43df8bc085bb0964884825921f2103416e5109846e0b6a883c25904da372c2068ac2a1df04fc8774f5f86823d7a659c5b51965441614f827105b1440e1388d58a20300540078060a1ff0e9c12a50fd846e3b8a87dc68b0c51050e77d846b028543e6135826d171542661819098a1ef006400780c6a1eb0bb417783bea1e71174299509f81fa055426a909f188543c613782daa1df02ac2085099a1323e5a876c26f04a9404e1389012a1d713a40ba856aa1d302ac85850e799822eba814c5af1985358e6b1839685070a0c81450e58972174a871c5af1c8d438634586fea1bf1c0c5c84d2580d2349286dc3ed0dfd34963f78d2521b5437614f82d8a1b71c0c55f4eff9dfe1262797c5ab0cea17c2692c7ef1e5e436c12c826b04da2e4c5c58153147628dc20e8d59053e006400781c704a6403c1af8b6501f604c469241f78b9a19e40fb4f2fa1b609b4135859b082e1fbc7978b8a9d5712e475545ab8be217bc2d585d4a1b71c0c0398d9d05521fbc5c88ed7171d4366166862a9b3b168c04b8d9c895b119c23184ac8207040c678c4db0a0d134e2698cf08b3311c42cc8f14a1af1aac295870107de066a832c30320c941262ce904882b71aac0ad47d9843a1f647294dff8aea37fa79ec1611e7943562d086fe9887165c62150d381fa165c0aa8547036a3f3c06150b181fa135485850d189d6140a867c58909d23ca2866c6750ba9432e40086daa19312d42754faf82023eba863c3ef20f1424e10b906ca093141c82485f09ecf3adc3f24f5980e63c9c38a871909723d9a736c76f0ef21dec38981711932401419f81cf1cd9380e3c6878f1c06424a76bc4871dad056e0ad85468f2f033407587971eb143161a28330a187175c31350c185de0bc412b4c93804a324a85fc4b91bd942f60a880bea177136c18480c49a6f34dc30a50b999a6176285bc301018542d63c68ff8a1672f4c07a8066a163055406050af81fa054c18180c2a15b1abc0998536a15707a4669ccd301d51e8e3d190a98e4e03aa1f3c03b07cd429e2eb8cdaa14b13a469a43e787ce01327b3c7110ef63d9a1f3cf01087a401406683e6a147326c387870d0ee21dec2158f010972428626f8ee4a13f3f340614cb3885a32cc30947a78aea3e0409c87a6a13b176c313509b82ba0c0c0ff909980323c7a64ac4bd0976325284bc30302ba00ac06180c701ca0064028821703fd424610b8ee29ea3012c02680e5042e3d42847c4c9211d049609285ea8ecb1d941cd473f89be135484840e983d2080c074873e9b4701342d78da2a12b085c2f550938076121c3c6878b0f1e1dc43bd8711085610b47be8e31009942462ca8500a11f02b472d508d9efa368e10b8da28f3f365429b43e787ce1e7c0f44ea59d4a0752845c1450156143e01d850e9ecf3c047b39004a11319bc8424d938b1231e46c98d430a3a421e2738d28a10b086c3da507d805641f24f3c7e313cd41c62d78d41805609e46a0461184c61abc09c86109c5f031c00c81fc8f6b169471785d88c1f18bc30747b38f6a1f140f4470b8e161fa208bc019014a)) (q (ReplayFast.packedGroup 6 0x1c4438a877b0d823fe43ea8797157a409c56347d5970a409c5e0479780e61c5c3c6871b194e1e5c2bc81371b2a410a3cbcb7f0b121b12360cacb177e1e6c36043a780a23c9c0398719196210b438887150ef6323c005823f030e0e9c5648bbd178a00ec64c84bb00960cfc3cb8bc709163c047be80cd21551e5e19f803b030e33045b7851102623eb407587210f86334473843a7830e3c9c0398719196210b433787170f1a1c4438a877b047e1b047fc83a703162b321d3c0730e2e1e347fc80fd0e3232c421687110e2a1dec79383a70f2e12145e047979982423c2c58f2700e61c5438c8711196210b438b878d1ff21dec2428a5314aa105c38086c70d76197413a81c91bf91b162438f58874f01cc38c8cb1085a16bc79384b90516054c7c6861f01860e9c73d80730e3232c421685af0c3e3c9c25c8fa08d832b2c5df848719324014780833f0f2d121624383e6881705a45b743c380e61c64658840a847f01cc38c8cb1047e10b20ecc5af1b4d002e00580510482076404a8ef883b3039c5e481d9048201cc38a87190ef632c421685af08a641b42f680350bae10f45e141d9890e2f0a0c5c41720f1002e02880e7159e002c0c580770e3232c421584b9085a16bc3ea418b81ce2f240058077159e1c64658842d0e221c543bd9011042e16bc2f585d702e22f0a005c00b01ce121409a81d91761002e0738acf1792002c0738271176204d4097813b170e2dd45e68cc1179e12242cb8f591785002e0738f270972049c5358a6703162ec409a812f02762e1c5ba8bcd015639f41b5851b1f3a31ec07e800b2161062e07381d9170e3cfc362405184b2014413383c30316372c2398e390b5e36748158b768317062c09a8dcb172201c472c871b0e2e16bc3108ca70f1a187c23e86ab1f562e4a0c5cdcb06e22e4451b8a3b16ee062c0388e590e2e16bc3c6861f1c7211f45c98ff90d8e1aec5ca8cc1211e328c6fe418b947628dc093813b03162e4a1e1c0510d8204d41e146c180a2099c0738b97005e08dc8148e588787014413380e7025e04ec5c38b9716ea2f34141c02f21d101466a780510d820a0c1e18127026e36d26e5c02f046e389a6dac4ab1759353e36080e717611b063608af300a12dc60938fc68d830a0c02886c100a20a0c073841d159e07643fc8e5900e212e42d787190fab1c4482446c18d820f0a255c44d09aa164c6da87d4850712ac1418b7a89573674028428380a22bcc1418050881710b42d78e388507039c2428283024e0f0a141c28301ce12141e1c4731f8e38e2141c0e7090a414412c8283078611cc77d8f871c7211a416685e709550f0e055905108e609642058a3314620f0c1b68e2d1c71102e04b901e85070a0c0988d9d16c50a0e073848508e609645c18acb012e102c1708bbf042e326438782831c7112166ce8b868803148477d4143806a41b2028c0510286121412c84011cda1b0612c812720a22dc2200c24101ce076472c83c58b5e405a0a1c05100460964120814316f6292c523809101f2017c20082e08287096407383c501ce39642d78f7102850f161208259028640841e2414380d22e1a028c14300a212165d5825901ce2ec42428e5900e216bc38d87170c3e38e4653878d0d5611f47d58bac890b039c5d88a471496049c09b8bad031711f42428ed71c7101460378187013609646e5825901ce01ac7748ac917922e443608127028e058472c807116de2f142d781cf0e321c6c288861f0e22329c6a786ab00a2062c29b4ee984b2039c77486c1159e41445b88acb1cb201c42bc85af0e361c5c30f8ca70f1a1aac8214ee984b2039c0938e5900e216bc38c87111ee23ba27d5c57920853ba65cb81cf20211b0607386c104b241445b88e6da0aa39625b8c129026e2dc45308a5f201938b62918cfa8d832e5c0ec8e5900e2073c38c871120050766094813716ea40f45e64143828607645bd86c11755389e2e48cc28d83096401782372212039c5258bb10b923dd40fc81f7038a1b04093815500e22eb438b878d1ff22ebc8478d238d761972360c23701ce2ec43608bad1cda12e407e8e2c8d8300bc12c85c91c4e42c20ecc14316f6050c0ec8baa890b11f471c85bd0b8a121211fc5af08fa38e20eccac3171609640ec81271cb201c40e787190e2232645d441d981ce2ec45238a4b03b216bc2de85c5085a3964658878f090a2eb4098823e890b11f428c86230d82197425484cd1a4615142428571092d07660738bb11c7211f45d681d91cdb107421587f9196204c43c7823f96d23fe487341d98c3e3e3452584b901fa030c7d08fcd0ba63e7411f800b801644620a1d0fd0286076477482591cb239b41e2ca33146241441e18b831f1a415c09885bd0b8a1b0c7198b6283b33964037809b085a32c43c782591f5643d480982cd042e01bc04d8153085a1ddc39e82510376076417a86cf0789404e0379013013543d65c89051222a2e4c6608ff917293eae72c806f013610b43bc87130eee1cf412c80e7159e2e5c3629013042e013400181d905ea3eaa809c40b2209050e0a1901295a32b4457650558b5e3dc2809c5af04b23dc4774c0e7170e39b6205901287872e0c0988efb16c5050e0a182590b5e38440738b97078601c40e787190e2240421e1c25900de026c0a9840b21ea039c1548acf14d62f24362829f1ab2) (ReplayFast.packedGroup 6 0x2b943cd4fc1812a3de27d5c59d1e293e9624687de9edb06046ed4f538dc2189a4a7cf01129e012a7a8c03101fa13642e94de5811605446f24dcd81163732784c0671852390c0f380be82131054084417b82f60dac8314ee78e2e1e3424e4edd89b237b276dc085020e3b6622990149abf112c6af4ed788a617ba762c2931d9d3ade2de8faa9cfb17242f54e5195ca3d42724c6cd20ae393a71fc47f02b21d826f1c5d7042e372e22385ee9aaf105c7094ca18b5e328269cc21d208534162438ec4993f123c3ef4c91889a3242047c029011d299e0188a668887025c2cf8443095d310e0e180508b2711c42c9844d1e2930ce138900e985300346f14b2384ee34e254fc13b1e992a4e1d08254951f30a46194a8b879e3b9a543cdcb00ed29be0498d5694cf110c26c8b2294c704143d7871f1d8d28c613e8d1e86d314941b44355999e05541aa8fcf188528ae25c8e3e82c70a540b14a238052395250fc02902a2395250dc15d1971282e38b8efc93ff124487846118af218bc7d2878d1aee343c3084755852a3f02396c0770e3a1c6c6908ca71a0a184a09ec2f9027a1cb43aa42fb866a0bea3d9c6870b4a1eca4fed04d0c5924f6017830303f924ee21084771db924e634e83588ff300ac76c4723927a24ec15989388d8b3b6c0b8467181ca42fa1f3c4470a0d0d560aa80fd1c9100065188001149d0b8e17682f319dd00e60118c9e8003299c8108000806f43a464c400185de299c3fc8f8513fe053c07e8a2707ce000450d85a121ce1b145434001829e03f451380011446121c8514001843a053c07e818705da439c5318e290fb23c9c688871d0e2a12e400180370e7a323c0618ea103aa3db40938155027e0cd439087230ea619c400082e313fa2a7c537803906aa38221f3c14f01fa289c1768a1f1516439c5318f27090e1c5438c871709721dec3888cb10f1a030c216815507ce3fe454749ff9416121c191814f0cb603f451389ff21ce298c793871509721dec77284df09d6429c21c4a2785da0bcc01490bc8ff3008c3fc4a158ae212e46e047f994ce3c2c0a780f920fe12e417982ed017e04fc0aa8127083a1fe45138a150a2210ac78487750ae6329c5158d950a7129e625c8a6d820e114c6f64a63a1ce01ca518c031029e03f4809494f89be03946e3449b888e37b2178c5c71dad053e72882f114ce255c12c8a31029e29e475b8ee12079053e24d8a63029d126e4a7903d0c5e126c531c48714a5253e81e895704b218bc518878d0f261c5c6958e5300ee022415f8a372122253a0a7d03d12ae096431785790aee297c531814f058234ac3c98498829f0c7c19183f1148e053c0be87669463412450842f1a0e60bc250bc055003d153672c8073024e15324a9c4790b8e1872178c2f1148d253e177813702522a4c73e8a6c85e328c48248321063e0c5c19182ef05e204d40958139142e39f451342f1a07a28c41f882a9063e0c5c20c904909260bc404f894e85e340f451883f105e20bbc12b829912ae3e14154831f062e106487386ab0c32412481e82a90926027c4a98f5300ee28427a9c71d1a561d8c15e8f53146d43a68428170a1cf09644ab507384fe255a824cf0b1d2a41245274e5185e20bbc7285049a07a299c824860f146d415630c85d4a09f124c050504985de35a2821c62f1f3d255e178895185de09524a7c2ef05da253c4a8837f12ad3c2e17882ef1e1532b60508caca07b40a451f4f6989b23da2815c2731d9d40a617882ef221d3ac618f832305de0bcc08e8eb12081408617882ef04ea095280fc5cf0869389607281271c49404e26c907ea02304a403887170f1a3fb2806c4d52021053e0a7900ca023008c080907ea01b146c82050038926027a7d6c5c90be13eae2e2904e9f43119477d436981560da48394f878cfa19727acc4791bb1117e22f90b49b4f385c6d38f358b8a3cd221ac03109b2111c21a4d89860600bc01d8c990096085c07286579b123e5a079c2710cae094c00c800f038e0d7c06380c105fe03ca7a8c0730e2e1e6a77cc7eb0d21372e6e587189dd3111c2f84da380761e343c5878f0ee21dec388842d1b4605c276bc4470bd93a263f68ef69cf7003472d4e718972398623c84471cc139b62408e889c8311f413a8e409c5f02ac8394e2d8682088a67fc44919fd389e08580609c07221c0e88892942f285c50a83309b9732c42144db58af215cc59a43c58ee20f142164ae595ca409a6d3c4d51d75353e085821700cd195e13882508c9f193c32b42e185c22e0c09a8bac9947133405680c08f2f0c0c3cb4ad195a204dc0948ade8f2f00bc3cb4c1f82a61b546214b7186d6095a51dceb102451f561db80c4846b175c655422b846a08ac1984797885a10ac2d784b91c5d1b0628885388b0b025460f43c58b5e187a145c28b00e508462438496841b08341088330878711f430f905716e215221d3c487092e1e3438b8e0285171c6465883c5085901466d58dfc8017014488b800a847f14540aa85848017002c028828b047d0b8609b813b16f50a2e23983c2847f0144005823f00de01cc793871d0e3212e43b18711196210b41d3809b0d822b245de8b81178a00ec64c813704ea16bc10b828b1756187c17086ab07de0e6c7a982f51ea22e42145c28b0c3e24541da82e08d833c9c0398719196210b433787170f1a)))) (q (q (ReplayFast.packedGroup 6 0xf7c05a8a210236100c05983c7041e26941a48fcd1b0a25e44ec85550d3a0d247e681cb0d6e05ac0d68224835f198c33789bc8167288405986f682d7249c05ccbdb125502ce1a481e51d26014c05a805b18f60f7c1e384031442083c08d80bb035e0784059899312d6266c4cc89970cde02e44bf8fe10fd2200c7e5855709e6265205cc1e70632016448b40b3869202ec1e38e9303c205ac4e889b9139a36fc05c80b282d70d241e38e9303c219a413789d3134625dc4ea816b130e079c18c8059124905ae34d82e702d509be1a483c71d2607841ae826f13510d7633483c705ce09bc4ec897d0d060d744c5820106823f843f48757019e13cc4e1435d83ce0c6402c892a84df18146df880710121fb43ee86310c66124c1588ef7124e262402c80a283c3269c4ed89cf13ae1a740f086da83cb046c201825283c33a2440340b98cca19ac4eb40b390021a42029c0b50172016c7678053017631ec1e38a21023616542a3899f13961adc34e865480a702e423f852700b631ec1ef83c708062884107811b01760d242b885470a8a2a546578ecf1f9a145c0d68e930d6e07940e580b30d0a014c0f0898113060d744c441e183c209bc2bd89a513b21a74112457b86823d22137c7f30f72413c2bd41e1932626fc4de89b90682198c1eb40b980b631ec1ef83c70806288408d80bb069202e433c80b51f9a072c72b86d70dea1a5c1378655049e07844b88993137e26f44dd89831f8a08041a082b11f7e201a32ac9cb136e271c4c2866521963f820f0c0b90cf202d41a48fcd1cae1b5c34b86550dea0bb463d83291a6a072c02d83df078e100c510820f02360784127826f0d0a0d74112c97913b226644e989891f8a0804158880720fe1d0c2498225008a02821aec66506b91a162a784eb12e50d7634887e90fe2200c3a28fc91336262c82482011c5909be33c80b506923f3472b86d700561adc04184611af5093e4b689a9134a155436f88070fda3bdc7ee89a103de26020f0c3491f9a02d4015807b0d6e249c332891712562fcc13789128173040405c416b84021a141a08fe10fd21d6c401875706ba05ac7e540b98692100c107811b017209140f081e7049d02e605c80b50806288465f8be90ded32fe1a48e93010611843164cb980ea1842602c5750ae630125f9c923122215544954bdb8d222f564008fc880b731ec1ef811b024e3f9402d449f8902187202dc11b0806094c1a4811b041e28842018bd5035e1bd45ed8e930c5a049c2308cb9093e028402c805b0be12fa627e85f097c704041224bdb8e76352470b8e9308fa188a5eac12718f60f7c201811b01760d2407e8fe517aa1cec65f8546825704ac5d8813902662f6a095cbb1184e04ac5f941c5838a19724aecbe312ba305c0958be897c731645f1812d18192f565ea8a210ded2f561a48fcd023635a24aec13902662f523fcc1270ff225726a3c46108ca15b265fcd471f9931ee107834911c9100e107834907ba2392107ccbf06920c2c32382ed196a100c819811b18f617ac4e0820f04ad32fe08d900e952b118c235854494fb04b45b44a7584023d7a4dac5571ed526c634586f68f33033c2ab8798935f26bc4da852b136128ee1ef895a94431a2c1f090c493830f7434682132189256e0be811d9476047208dc3db0692046c472c0fd083108c6298852f11c9046e1ed834902360c2c32390c5206608c42ef85ea8ff314c4297895a850f38b43308cdf0d2109be1a083d682370f6c07e8287030609bc2c4811a84df0d241ed80fd083209bc862411b87b603f4143811b065a070c0c18d5108ce02cc0808042850f0a1c1a483db01fa1064137c1c304de0a6a143c34907b603f420c90c50c9e116c05a8cc9197e09bc23287f913820a1c37a9057142629845358a4b04da1abc4c842878d16191c37b82870dad27064e08a19145204e451049c193822a5409a8a7c938304dc09d8a7492e725cc85189c10aae272a851c5550aa6270a4b9c97512e615444be4c5b8d46116a4b0c95d124614ac490495d9252257429689609697316c1318265169502ce05c80b29e131c5c85a4be580ce30a45f28f08a123114c841cbd31ccd3b7608384491db9366e2c68d9a9ef7061c0504f6388ea1f7a75cc48d1ef51e8e3d184e49bbb003c6ee4ea5a0f2371c79090a48dbb0a7c12946b783ce1ada1ebc3d70d26200436e4e8d847a0a8a722cb9920ca2d9a543c4d91ec50bae2da8a8685d304ec722400985d20bac0044dfd8bb617a26b5c5791d723afa691c6e907d215b23a5c6671d223a343f547498e921d2c39c87111d4932ce31086230b8a16f469146a78d4e37f23bacca519661dd422e8d6a8ca7192432985d48d731ae4349507f8db618d43ee880886330c9418c8244a0e70a047674a3182ba28c211fc4d5047d37ae26a8deaa0d700fc5e94f2b805a11ec2488f2a9a0b00ec6824f6d891a129a543c26b150d3cae2108f6c8d733cac31a46b7868e3f321fdc6b70c721ae21fbc2ed068e0cc2186c3fb061a0fda826c1b1083141264cd82b113a91f2633387c91d2104262d081089c9f11f47274f73889a3dca821c02f2175408626a90d2842b0a9410a4ccb845e332a809c19f21053a3e0558e8e85f719cc17d475589021d52807c1c321d93f5601f906a9afb0d047ea4a7b829e29ea553c001154d16ce2d98d7c8f37) (q (ReplayFast.packedGroup 6 0x108c66c825497e7178c30e4be987460ecc12a4be580022a5a5f1c87f0696233a5e8c3db04ad2c9e345869f09512b8e295885c95c321fc0e888b290a715c468a46b78cf207ea1bec45301450ad615c82b511ba179c43f416f9172214c0b7837d0d6e22a256fc67d103d2b76454837f11712b6e56c888b06f622a256cc37506e6221a56bc463002201fc1d8807c95ab05140284ad380223952568cdab09512a5615b888a9447207c1b988209443208c41b8389103d281e0d485068f4319bc10d877b0f410d4607d8350940b041c2298f1082df214c45c838311a103b6066834301da1a4a057c16f015d27d62d081ad0a0127be153825704a20d7c14b43d98fd61ec4674860507b21ac24f6c33d204a279e67289a093c30f7416789d693b70aec111831107f127661a187c893af06b46c049d187de0aec39149cf838609dc7da49cd8d461b5a4e5c0db01c5270e76382611ac50d8e1d0836e85970b2c1b149bf85760fca4deccd50fd126ee30c8c108c37186c64b49b9867a1a524dbc541198d0f9608c83e50cd526d61dc86b6935f008c5f249a9834a36024d3c34b05a210624d2c1d30fc526861e583f2933f0d141d58418933736041b887e293330f741d982c708311c8619e83f919ca4092155c2ab1fa518ee79c807689cb0d0c0668fd90e421c9c66887f509ca18ec34943f584fa02720b6c69b07e9043e087816c90bf0cd47e846879092213c0e8885e849f1a1c102824e87eb14bc1fa431581960c52109c68d04260cc24cacb2b0c5e2cda4c5cd0b20bd1b4e31382130c591b0e35d861c842b085480045d18d1e1412267c511026609a469b8536895717247ae40ad824e02b456e84cf09562b7c09d8ad7081e168c22680fd1b8e06d44ca86fe815b02b4267cb6315a204d456b84d50b2a3cf20e2c6c30da610dc2e884cf038a25aa056c0ad13162b7c09d898515ad265e18182910d9e3e522e1c40f1c2502b60568ad515c6349456c849b81fa136424d40ad824e262c56f813b15ae2b8c056862f0b862b4c181827713ce27822e1c98b15be04ec56b840f15c618bc72987170f1a3e4483c8ae0815b281c502825904ca09ac56a8ad31a4a3d743258ad90b86133c056498b940e2814093898b15c6265c56a8d251b5a2b624cbcae30c5e09947b38ada9317262c72749958aca0fb47ed4993990a344c789498b9e6a385a4c4c68f09fd261e13f8fbc930b103c3678e12930718bc00049819b62137209ec52d0279185e30b846c8fab1f54060497f88d23ada4b9c27f0c4525c600e896d87b60f7412b496b852224f24b0c5cd0c961972490c46308ce1f7a489c4250846119c2e685e11ea61972472c6bb0d8e12a2306c45d0c19202618c8b268ebb120401481451f4e202405041e380aa08b40f1472f8daa3ef430e825921c50f4610082b11c5905b61e88d0d02da1cbc3ae480b87be060a3e3cd770f8e14da404c28d1a4d1e462b9850b0f21201612080911b52018a242c25f17310ff67fc877b09090efe0a28a2282d71a6c0b5436386960824122422b83420262056c303006243dc063893d1f2e02b405485c304560ff41b183be8adf173c223856e900311d464f47f98f1e15c410847b984a2094c0e48367098d196606d8fd48a9709942a58b86845b3b8c054822c8c970d9c591454b84c2097412c87b90b8e1fe42e48bf70a963f1c0938a7112ae17142de865d06ce095400c836d1f7a2f422a5c9570b5e152c1b285230162048c0938e588a9716bc72c86590c9629c40938bd108fa1b5428c854a899b02b426647f98b922fe2266c02f02c20c0c26680c68f73096430f82610d9e2dea3d0c7b502e11d46650842c872b1244372839520f1076e0ed80c48e93112c6b646df89d205f235ac241010e0a8a354c6cf1b191a163578e0685ef0b941e6875105ed18fe0758ce31d210fd61a186610d69063e0c783f48627063c1fa83131dd518e61f48de885ef19b41c482f68aaf0c3c188866d0712201468e44bf896613021ecc6390c7e12fa195c55707b226d47e587a110150386176805307560cac19780fb1b01036e07080da8cd70ea4751406380c6010401f90b280c70184031823301e91956227910a8b1f163c7f346318a1615cc70343d589ee1c02179c4731f5500e617682f300710ebe19b87c885cf0e443a4424f87aa032c3ab405380a60ebc12789b105cd15ee6048c05180d145e21283688807342421443c78d5212a21b4c42108c6188c2ea42299afa0d04114424f80a60ffc2068349049e43141818be309fa2be2127c05307560e74127435d805601ea1adc35b135d0b9e1d5839d07fe0b9a1adc35b0a6214b44fa435b93de14bc4f64325804201ea173c24f218909be71783691c65093e0e38254844b17c410585e8841f008469341e58ff225820d7c833103a0ac440c416b87a20d6a029c20f0692014c19288e4823719945ed40b390be007a02dc855003d014e05a805b18f60f7c1e3832908062884107811b01760d2417680b31f9a072c37a80530c7206bc69a816b049e02e40f289cd03de08920f2c0bb02d618e412781af0cca25c44df89b91f8a07bc40389830fda3f720b5c9b70cca271a05cc9210cca249a029c20f01661bd402980b500b631ec1ef83291442046c176816b1a6a02e4080809883c3351c7b640b997e602e448d416b80b602d44e3805b18f6) (ReplayFast.packedGroup 6 0x30e4617800b16850c462338f2281c30384305424f9032119c1278d1d0c4d093e378805e835f0c7c20c40e18a9e154456f882880bf03842128423049e017c0d78819106e20cc41183390df220d434a87f10fea1f7438489bf1042336433e86470c650b960f9830e85a302cc43241af88c6093c0d783ab0c460e7400d846b075a048c56b805f05a2103c41b83eb102a302c5a4812917c106be0d7824f068a0b444b88418835f06bc7fe80e1049e06bc1a281eb00be0b441728297103220dc40e81cb04020a1c41a42e588c632ea0d7c24f068a0b441ee81af083107ae231861d1d26188a0d7c05f049e038440c88370b421bdc41a8e030c4a0a1c2f581cb206506ae30280b30706230202fc0e1103220dc12780e103d60d14168846b08c6004400b8833035e0adc1ee881b133e0eac749861d1c9220b41248bb10cd220841c1869b102a217405e9013135206ac413881700be204c2a1852b067e2c2c3588aab04360c543ff424f906a207c1d7824f01c2206441982b7103606bc40f883706fe0924410424f81c20b444b983110396206441b8833106a207c0e6824f10260b941b88cd514420dfc4d483db10410b9641a83af103d093e0708819106e35f43f487f10fba206c1a0881f104a17841d7882f103e0b9441b837119aa0dfc410824f0bf218ca127c4210ca60dbc1248817049e2072188c0e1103220dc41a881f1d221fa44018311050d37a61018e2c99eb199c6504cd5906e207c1c8881495bb242c4598389119d25ce070801d002207ec231861d05a225cc3238c2e954f220c302887e92e703843afc819103e074441646479c9220da305c555102d07ae40c88330576208a070c83701c2182c0f586468cdb19b430288ff0fc622ba336c8b30fc62422323c0e107d620da0f5c1eb1c91182e07085f9106e1094210860b0c9a1754724460b8c1638cc16583dd01c217e421284210022005c33685d50bce191c03080f117a519b641b8e4901c1182e336883701c217e46f4860a8cdb38cc41b80e104920fae4198609103502ce00e8011002e006c059860510c10c3e212842119a90386231830f0c3a188c1f580e1068e3a4a070ce3308c60c3c3118249106e19b4070860a87d7118c4b9830e86b3109421182ed1f0d0c3e07082d1061e20cc411881b05722e92187c3eb06e2038418788371c66092441188210d360d643af87ff1bd21aca1f5c3eb1762038418788371c660b442318011068e2b74124807f151e2a1e4458389110d0fae5438aa707d52b766cd8adc87d7005c719820905a20c3c12280e11906004437c83eb08a6389a305c60b1045038671982d1061e0d2c16583dd106e118c00880171cae187431185e7106a0184070881f19ea0dc41cf874b0d36208267ac3dd002e33d420c4e5786960b2c1ee80171cae2b5c50284189caf395c14b837107560e7c40f88210d361d2c41a4e57803a206c12a8a8f073a207c72b8834951f2ec45478f311e8d395e1c783ae861f20dc0e5830f03d607bc41a881b103e0e3c3f14c838d161be2187c1cb106e20b468e8669105e320c41a87b50f0e0c3c3f586949c9320b43028832860b109400e8011084607f482d83048d3b1a748658e909c67119c3158d1d8bca20925e8c01d17a1328619b8ef295bf108c06f84ea937b1094211868f0cba13b4340476986861a4a336c66d0cc222d20cac01d0022005c00d88231f76065440943598d360f241bc83588c1720d4410833d0d260f241bc89bc87f30cf41fc87690fda1a4c330866312010f6616f889b1942225a16fc60b0c12181c48042d185be0aa42128421106e20cc11b88350cc21a443f887f50fba1c241ec8adf0bf218242ea881b0cfa0b44162881f10462074199838913412b7e1548837106a198434887f10fba18cc41943d9906620b4302863286230c447018d1d10710b7e41b8819055220cc41a8d7d0fd21fc440187dd07b20b7c37c88391b7e2074163881b0c1218ca16fc819106620d46be87f50e121fac3a9842508461bcc41182df137e189441085ef0bd6336427e84f70cfa204c4138eef103d0f6641b8819106620d46be866105520074008801700363eec38086f7081a104c4128e031ebe072c56f85e1105a074440f830b0cfe209c29583d895bf20dc38086f7106a198415488191c063d7c56f8e2f88ce18aa56fc1cb1032118c2128421058e189440d86230bd6073456f85d49c070804101881d0c4a20ba6f4c4250842197c33486610baa23fa6d4c8df117622ac1bf83ae9b370e241bc88a6937f0ce41e48379137d36161e4837907e52a1e2ce84ac839f072c0e743c787c20f1a339c67305f108ae167822a86270e34189444988922a1a6b6c3431fb1358e2468d9a82d70e0c0b54d37891e3b7a689c02920cd143622b850c81e743040794d0d88fa3922685c4a50145342600e8ce585aa0942602cc0510f621cc0e98870872705d47f143818702212c1c1888887030e4c1c0885090bb21740d581b11029217600e8011002e006c42e81a71f750f1e235832907b60f1a671c27d03e129d61578a74839f109421081cd039e22dc4808cd58cfa175265fc86f108a24244748f3711651ade00e80110cea1ada4fbc3dd13ed328630288929823118c0088c108c1723f4305890a98f70e7412a4c118106069c03f4c059c0607340e788ae97ef18642e28425003a))) (q (q (ReplayFast.packedGroup 6 0xde46c286b3056a17e444682e51b5101fe42088c911c2237c46e84b91fbe1fc43f587dd0ea63bbc455807f027b236430288dd0bd2189444f82b30c6501fe008801b0cfa07bc81987d50a2d01f646f85f110ea01f446486f50de6238447186611afa1a643f487eb10061ec46df889f0b3a0f7402f82cf11c206c446e801d0022005c00d807f0d6617e4304809f111a01e409e805b0cf63bc4469413d884209e42d5407f80be06c4008801706e2275c03280a080fb21d41a088dd084a108c15d903d00fa238433a86ef11c60f3c34a87f50e120fcc57c88e50cba1af41b8867500fe22ac17289cd111a0dd445d407f86e219d41b983851176223430c89cc80fb0fbc1a088dd084a108c3558d7d19061be43f587f50ea61c244df88bb0d4a33641ac867b1156234c1c4867280bf01f402f84670dde430c03f883481c30bb433c865c80ff20cc417868d00fe038409e807d00be1bbc21284231072207c40c83cf1d223b443f8838514461d1440d82ef0d46092432e881d0cea1d7c1e840e180fe0384346813d00fa017c37784250846119c2f1862d207a350c0c9881f105a206c1c289a4832704f412482c514462e62070c13d00fa017c377824f062a20e440f83c90d3901fe03e805f0dde04f43468679084a108c176865d0d460be434b807f0fd2200c36d883880ff26e409e407d833e208c03e805f0d9a01f402f81930a82209c21284230d921af403f881f066603841b9882105de0f9466c865d102e20e434788290f3220d2070c05f00fa1af436486d101c1064e03e805f08d6118c40a85450cee1b4435e86cd00fe207c1c380e1869a2ec481e84ad106602de3178baa816b0e14444407f80be01f435e86c9084a108c176865d00fe1354799407f88d6118c05a8cea80fb02dc00e801b0022005c7dd819f00be12b487081d3033e208c419819300be0044231807f00fa0ef418a837301c22eaa05bc0b7003a006c00880171f76067c154805f0326074e40f82ed032b19e40ca4193833e208c41a833d00be3a443fa8709190e1db440b882107ca20540c98387061902de0cf80b7104504364e68254816f067c87084ad021a017c0e983bd016e2e645d5883301c318bc5d8800111c902de08681d3016e061c070831500be0ef441086a307ca26ec40b882d079a1c8441a4315904220cc12482b310390b1e12488c481c3067c870805f06e60b1c07088e505da207a070c05f021a074c1de86d70d3e20cc02f810d03a60ef414b81cb06e602dc0c3801d0022005c00d8fbb1072038440f8fc9016a26d4403880d102620643a187090676276a0e9c19f21c2017c2128423049e40f46a188e5062a19e44e681d2862b02dc0c3810d049e108c0cf90e100be109481e8d4317322b64472801d00221bfc593867503fa0c541eb889306f60f3439043d7870a2a3c459839d8c0e22ba1bdc88907ca219a18ac8b5070a226217cc3cf0792231a05bc0b71069093e40d82b91065074e5cc881b06ea208205bc1d3033e017c05b824f032b2c9c37f418d84c62e1a05bc10d033e065405b80b51056208c02f833d031a209c40f8f49102e19943f583e50ea620841b982f883a7074c163c05f0cf2207a0e9c83500be1b1c36586750cbe067c7488ca1066e1fac0e58753052e0be40e98893070a232a0e9c1d310350436008801b021a39340cf810d032a06e4127805f08d6119c593882b102a20e416380e11aa229fa163c4250846350c163865c849f12b453d413d833e208a086c10d033e007400880170036208c40a8fbb032604f425682e314f504f600e801b0022005c7dd813d033e208c40a819300be11ac212842308ce350c5938d511072038407e8a7e827b1b2c02f410d833e017c235801d0022005c00d824f021a41041b68823102a3eec0c98315103e0ccc1c3834d0cbe19dc09e8826869b007400d8011002e3eec02f846b084a108c2338b270cba20e46a880e1175d0c5600e801b0022005c7dd805f08d610942118467017619e44138b270cba14b441c8d5101c22aa2127c0fd0e7620520d7c01100360d320cfc24f00be007400880170036209c0d78187033e02ec3788813107220d437a8fbb01c2139441484ed1049067e0cf81af0022006c67741af80be093c4138677033e205418a8463002201f400e8be9084a108c163837b0cba0c5c0d7437b863a0ca420c431588c600440cf807d049e017c212842308ce0aa420b840d207a209c40a8677058e3c8c32e42c788d6006c35186bd02461cea0cfc19f00be1bd4415419f858e067c1ce80bd062a20d4409881f1042206c1a1837b0f910c5602f839d0cee108c21282ef0d460c4432e42c7849e0b1a0cfc24f033e0b1e05b8826833f182c127819f058e209c40980e1106a207405e834307ae199c40f419f80be0ed40cf83eb0c8e182c212842312e210644cf831d062e239414b86b70cba1a8c18a4647876a0d2c4d3899917a1182e02f86f110710fae02f83b508c63e9c1ce80bd0de2316c41c8315903e03844108bd506290e761278826834b19dc593419f833e06940c3824f104e204c40b80bd0196207c19a80eb0e4e1fd418ace911069093e127821700be118c2128421003a0044211801700361bc437a883310723eec41a83410cca03841eb8bdb103a208417786a3049201fc40d8311056e239432e86750cf21adc416875f0c0e) (ReplayFast.packedGroup 6 0x2b4c0d143cd8f9e017a1bdc011003642c20d1c1ef016a0ae40d1430b9e46239215cc4170dfd07be00d81ef079a014a0f7c1ef0572017c0d4807906160c741bd80e08617017c0f782b900f20ee40d489b50cf200441858e931986027a15cc2b900a6006c1e6c4fd00220eee27b80c0857307bc33c853f0776007408682ed08c62394310831d0b9240ca0f7c05309fa004400d84f70189068e02983d700bd02de427886110c62124343884d1d22337c1e840b585720f34345869f01c2014c02f8463003a00440f7805d0bce07f41f283f30552027405083190106061c0a081a3033a304433589b7197e02d405b8bb087e70f9400882b90d161a7c070801d00a607bc2f381fd00be017423183f317320274050831901060504608866b01690fce02f801d033d02d656d88b9016a229a1f2c05303de017c02e82b90d16109421183e5055240f46a143e580be118c008809d0142055c04143d788a602720f7c2b90d161a7c07083cd206a0ed400e81ef0bd50ed6212842121990ae602f801d07ca0ae403c83b5013a0b2412b81f1027e026a15cc3e50d161a7c07083f30cee0ae21c3c05f07ae02821bbc387109e0ddc4534387870e0dcc42843f5884614040da80df0ac213aa1f9c6ef079a1a2c34f80e100a611ac231801100361b5c2a283eb89f602fa1f2c68b00a610942118d43207a0aa402f845307e90f5e139809a879b118c1e682a9207a01f471c43cd8d16014c02f8463079a01742f3862111ca096410b85f9062e0c840008a9d141a091414980c914490f363458bf70bd6189486088e4878f2b8447e43b588a6014a1c4c46b08ce1b8c2b343859216234415d888286f7017c00e86a3013e0b2412b43758b921b0a112c37511a20894454437586ea22dc1c2889a86eb0e2c543434f969a2eaa1a6c9e104a10cee15d8a9486571be437b834b20990c5618f83c6861b0ac415d889c85f3168405042298452243a162c5e30c4d0ae6008801b018d0ab644083af10e5093e5e985f081c3109421180e0845324243048898844b0bd41c78a8683df1894128419f859a09420c9c661067a279c34940d78dc20d62069c67d084a0da40f785ee80fb19d4593405b90d62b7c46a405380a601f437f805b00a601f4380405b81a6014c464807d11ae237446f833d21c2119c23184a7084a00740088423002e006c59388e51a8619d433c88d911563a443f587f50ea61c2463e888d01ae22ec124889f056627b4643838710d60f9402d40d79d221fd438483730eda2ec45d5860f0fc5034e02988c911ba237c212842105da0bbc326903d115622ec15982b906e6227c44686250fc6072c82a85e880a7014c378805900a601f402f846308ce129c46f80d701a60bb418b831f1156275c20c83371082061c0d0886b019618fa0b5c5d90c7a3bd206bc05f08c600441da83b3081e020c04f40d380a6238c03e88d708ce118c253805900be10940088423002e034c0b58af91a86278406b8065082a02820b5c34b084a108c23380d71e46350a06bc3dd11be017c4f08419108206841a1869510d61fa42aa88031f11034e233862c80b3016402f407f859e3392029c05f00a60166167819e80a7064c03f807d0d1610942118053113e189437286e10fee13ac191865d0cf617a2029c19311c201fc46f866107c2017c02989d710821da43f4875b01a6016420c40d380be11ac00e8011002e006c0d081a710d6016c08f816b03e222ea02cc42306361b94275405391c201fc46f866111ba119c03e8463094e0f8446b8371081e014c420876901a61fac311888d0f6218245c382ad18ae15e41fd40538326238403f88df11ba119c03e8463094e0f8446b846b01ca13bc06b805911a6150c02988750a5622ac158820118a2266c0e88229007603520c9c8e100fe237c46e846700fa118c253805f0326236c312889f0a0a06b402c88750562080411480450142067e684805e832701f42338463094e39dc02c850481a70dc44cf89d91155016602f82d700b206b4050407f8dee01f603e88df00fe238c09e833d06860cdc464884111561bd427c805311c2234c06b80d311aa0cac435413d91be2374471805f027a232416b81b10dea0d2c47086610d321a4c3f487eb10061ec46df889f07ba10641b886b30c1222344cf839f1b5104f646f88dd11c60fbc37c86950fd21fd43ad8709027a0dc40c988bb05de1a8c112819f115508960c988bb08ce0e1444682490c59067e21284230cf20d1c7e6865d03de0cbc194822483270dcc1ba88ab136a223209ec3cf07e60acc15c889f111a092449c88ba80ff01f446f86ef0de623844648661067a1a4c3f587f50ea61c2409e807f068e0d3c45588410712217a09ec05f05520b4c166888d113e0e2c4d0407f80fa017c03f805911be237437988c9067a1bbc4708661084a108c34987f50e1204f40c985c90b8a091466c82091176227c1598d848327237403e88df0dde238437988c90cc20cf434987eb0ea604f40cf87f50e121ec43f887dd00be01640c9888d07160ae418683fb18aa18dc57f81d39b46409a0cfc5f90c1222340c9c2e51dda22aa09ec8df0cc20cf434987f10fba04f446e407f91be237403e86f311920cf437788e10cc201fc46986930fe21f7409e88df0dde238433086f311920cf434987f50e121fac3d88425084619ec66c88bb0d36)) (q (ReplayFast.packedGroup 6 0x72c02d88d311be19940f98ca11155063e09e831111ba064c02984a90d2e016c46988df0cca002434887eb0f6233a42c484630022108c00d85f906ea1acc1b884c10966235427984eb018a0c6c81940d7827a0c4446e819300a6035c254413d91be197c34887eb19d21fc43de88dd0cbe0c4402d88d30012004400d84c10c8212cc46a813d11c2130c46b84f3018a19f446c86050b6d04f646f86490cbe1934004805f084a0044211801b0cea23946a180e111b2031c45585b70b76074430381cb10ea3204446405b89b623740c98053062212a402d84f911be210409e8343084a108c34f86f319b2238446488bb0cc20f241bc8693031e1fac42a8753017a3f44455413d80b613e442088df0686168418888dd0326014c254869700be004400b88e3027a019443a8fdd0fd2200c77a889f0db602841e782cf1191016e18888dd0326014c25480090842235c0d581a50d46238c45d8191035e319c2a8855500b506be2a783891f9213bc40388df10821fb40e64191862223740c98053095206ac35188bb034a238c47288d7032215e42b98fc9100e1fb40d7838909de237c42081cd86861a520d7c00908423064636862f0572312a0d5c8d7062223740c9805309520644004805f084223842978855035606bc2bc85731832069c70941af862223740c98053095206ac210819111ae23842978855017a002402f8c670aea30540d3813f02a6232437e81f11b362eaa0d5c6e30ded064e2318467207d0646004842109aa2eda095c4670dc20b1206bc6e10ded02d60fd83c7186901661fd884680a700242108a97130640f2004c053016a016438080090bca017c23390d90321002606b80b500b2014c38086f90bd613f431280091196240447f884310f622841e582af0cc2064c10083f919c20dc41c68379031204ac0d788c1035621b2004c0b500b21be406b85eb0c4a002433481cd154e16d430288cf114629d448441cd81ae014c05a84630c3a04ac2298ace8347121c108877f087904ae05a80590df2035c2f586250bae014c38084fd0ae2068c231861d00be004400d812b0b12064416c8259039a31c463984891a2a030403c8b5a839b02d402c870100a6068c2c4812b09fa15c423180d70c3a017c008801b008e31d424580c11efa049c03c877d1bf62d7a023c4871b46125a004c0b500b21be406b85eb0c4a175c029870109e213f4231861d083620444688883121e0e1442388f1114a0ce434190250cc603341e582010fd23d7c6708cd10eae16d40238643154200243c18e6e83630abc45141af81ae02d416841ab8d4a0dba0c8c5a10799035e06b812b816a01641ea805281af02d402c8c830df2035c095416d90fe37a4481412b816a014c02c870109fa048e008801b018902ce0e688b080b306c402c80b500be118c00e80530dee0f8405981a7017a048c30e81cf1eaa0f32091c05900a6017c05980bd034e02d407682d500f2043e02f846308ce1f7c1be40ed8cf6109400e801106d2179c0fa40b380b206c402984fb016a1bdc212801d0022108c00d80b30cf6336405f81af016e3a4c12a40b7884a0eac1818368816711ac0d880b508c6152402c805309f613b407686f70c3a02cc05b840f081a0f3205bc3e100be2ec4087885910c620ec33087690fe61c1c05b81f10702214416a837f109e267c0c38d6c816f0f8402f846b084a108c00d8123023e33640d0867f109e0e3c4258249134e02da087cbb100be11ac212842300360e440878123023e33640d0867f115a14bc41f8191184d043e5d8838300be11ac23381f1025622f445f81a10a5e15a4434855318ed02ce02c81b100a613ec27680b501da1bdc02f846b00360fec05981ef030e0684207811f03e205b430288f511de231443780cd0d360e0c2a9810e82db02cc47988fd11fe23040d5816c83df017c05a83d905aa0f3402941cf80be069c00882d5076201e44d38f5a81db02d4487805300b202d427d884706861a5426a80b500b2014c27d884709da23c40d888f90fe21fcc38380ed116e02f443281911ad903b63a280b500a6016427688f109f6211c066834303621bdc1f0868b121623e425c805f0cce07bc4329009034e0b5c44181cf05aa0ec403c84db06f633d407684a9043a1b8c5a38db50d71073e05a888300be118c311889b039e0aac1e682cf11490b5e02f80b5036223e402c805309f6211c27688f1019a07bc43281a705ae0f320f7c343032218fa0e8c1d119e906b63718cfa80b301641e883e1035a017c008801b03de0f5a0d6c05907a20f8402f801d0022006c0d689d7095a139463d80c689cb017c0d6805907a20f844eb84ad003a2a4a256c0110036267c1d880c687f721143028842879b017c23184670fbe0f321f9c01d1ea908c611888eb10ca14b447c423184622b8c42b43e580be118c16a862287a30f940d8c05f00a612940d883d087af004400d80c507ae33121f2c0b50ded0f5e008801b1a9507be0d380c0816b02d40d1c44d00a502d60f780b50dfe068c02f81a700a60f4602c83cc873b22cc1ce8886834707bc05a805f003a1bfc03f81a300a6017c1e6c45301410dee18b903d055210620d1c01b00a6068c27a801109da03020d1c1ef016a0f341e8837b0346118c008808303de02d4233805f002e006c37f81ad13ea105420283b301c6331c369864e87a3) (ReplayFast.packedGroup 6 0xb040b5890c80ff22cc02d805f084a108c4858add06fe0e44462886119b2069c03c8d0b0ded01f62f3805a80b3005c02d85e7002e175c23380590c4e118c23381f300f9016602c805f003a023403f8700811b016415480170bf204342eb805b00be13f427b8e2f059e0b244458899113621c441e888f1afa080c3f582870ea6072c777830f110d016600b85f9021a175c02d84250842119c02c85d50cf6248431386e5011a114c17c805e811b248402d800900be11ac23184210a86114c0468c49188e420462582310ae6345444880791689023623584630a860024210862f160230dc632821d110621e4295887680b3005c02d84671242014c7918912802f175c09580d700b217ac1ec85f900b6017c02e82d3002e0c6414b8125094a02344d38700824b0f6402f82d300b60174233862b0596066200bc3d900be016c00b84670036079c0d280531e46189c67686e1024a12a44de868107aa13ec4d381a101c506961ec805f05a617e402d80110036129437b870107c2073c4eb80be80b3002448488fd0cc6169402c85bb01c31e1c77c40598bae17ac02f80d707b204ac2fc81cb01c20aa414b807910c2242c086805b001211ac2318421042e017418c832b00b21c0447a854907de14bc62c8b0305ce0b0a02cc90b1212016c27e86f300b2233c1ea831311d1038606b890b07b204ac2fc85d700b6002402f846b08c6108407085eb1732085c64086af10c231241c68549119e2f8c02e8319209905be229805a81c304342eb805f01c2225a06bc0d70256175c004842108ce05bc54886270dca1bbc5938baf124223d43648bab0ae631620b7c0d7025617e4086805b0012017c48488fd112e169433186910fd21fc43e187bd03d234042dd887f040a072c02e89b511463204165824902dd038616985ea81af016c2eb81a90bd6248402f805d06220074008842308ce189c370862b19da1b9437781a50de2038410482cd03ea035c07d850107ea13ac18d824503fa01e404e41f59ef6017a0d4c46308ce07ca0b7c37702dd04ae23184250846119c09581a90622350c0f9c7df00a506a61b8810d1212225c1dc83af116504ae2eb812b03960f6402d8425084607cc0d4839f0e021be466c84f70d0106a61ec81f300be17ac169805b00ba00740d482cb04ad06a602d805f0e020f0425280790352028a0f9c05f0bd60b4c02d805d07561c0425281999c260282095c3710bae016c02f801d07b206642f582d300ba04ac1a383a5048a082412b419987b20dc42eb85eb03ce04ae336890f0fc622da086c5d704b204ac0cc810d05be067a0f7c009084207bc6158263186107be1348484833f0964004842115322a6c2f581ef1872067c5d8805b00be017400e825104aa0b2c10482cd06ce0914254834707aa1a020f7c4210012017c54d8259084a0074008842303fa08dc128825507c607bc195830919b107be3258304821b04ac12c81990bae00242128421003a004421185eb021a2a6454d81ab9a862ec40cf8c3903a207f20cfc2590012017c210801d04b6067c626410d84b2007408681ef12a2017c12c801d033e06aa0f7c10d04b20024210801d002207f411b8a8903a336ac070410d84b20024210801d0022098c12f81cd03fa19e40f78b4b1d9e04320e6c009084a10842118a8318622a146a141ab801210942108423151230ac6a18269173106662318620825704ac0cc86bb0846119c8738f2319f5066612c84630c4504ae0cc821704b2073481a81ab03a207bc0958259003a31ec64141ef84b2007487f41ab835609640cc8217039a06c42eb84670326085c00e82291f2e2ec20d5c1cd04b2066410b81b100b60024210837103a206ac1148a9b1225074612c8199042e073481a81cb04060d0483d82590012108411182ab05520ad415b8b4b1146233c60883dd1989073612c81990406002402f8425084200741da85d5061e197c0f78fe10fe21d140e6822504a20b3c0e8825b04c630e20e8c009084238b41348c4c839b07bc0e881cc83df0964004842104523d5c45a41d1856e33747f088b70fe218247eb41cd9212337445941b1884a1084008864d221217520ccc25900b610940088199035606c432683690bce44220d8c05b0bce06640d881cd061e0ab20e6c87f0356220c30481b1176200242108a9b04b204ac81a41b18012108443f81ab1106182454d805b071e21cc0d7c913061d06ae12c85d700b6004423383b50bce44240c9419988c6096431190e70bae119c0c9c07d0c4d064609a818f84da01da09ec5951f5d04ae325835881af0024231842108463054601862f1836239430e812b19f5034e18681b1119d016e02d84630846119c46988dd062204f446f866501a6129c02984a909fe035c3fb8b270d46153c4718bdb1175034e02d88d311be199446e813d0622064c34880530fd212a4401869701a62c9c35188e311760f4c36d40d380b6234c46f866511ba002434887f10f7a16542c48193101e118c210841b11c2034c30e88d90c0a16dc6318c6918da31ac2d384870a16117a069c8e1027a0c4446e819300a612a434b805b11a6237c33280090d221fac3d885950b4216242b884250842063c2ea8191111a18246318c6918da31ac60d86b3090e3fe4298838f07161e2c3ca88ab11921dec39b80d30de6066c0cc85d711c60d0c3cc84388323))))) (q (q (q (ReplayFast.packedGroup 6 0xec0a7877b02e2175c0d2870f009a0adc84a85af0b92391c59441a58e2e017602e8a1916522cd463c80ec833f17e40cc803b0f1a1e2c3c787170ef61c440b8804d0bae085c15b80731cfa2ca20ccc12b165e06562a58f6682db00ec60b8b33180e01742a58e471c5205b20c9c05d0a96391c0b6c7151a221e84793416b99122dfc0b684810076121c5c18193180605ac3c6878b0f1e1dc43bd8711085a05c47809005009a07a4066821f19a505ae0048a73029e3fe40b58c08832705b45c18487029e326c38687110ef61e3c7808ff9092e137c2b88a33170a05be248810f1a5105b60048481029e3e0c5388bfd17f2011c2b98bff02d71244087846c8257121c3f28f9f20463bfc362878b0f1e19bc2d2877b0e2216e478090050f82033419f90a8824b121c8118eff1c621b12091c13b1919043e28e86e5021b427407040eda11e03866c686bb1c31035e283805b0a09034e10b9071204502de04d8914816b12446e240b38b9225aa046c3b91f9901fe36683c300fb096480e854c80bf356c5dc405d8a9601ca02dc67b1839016635784ce80a700240558029023e3a3c0c1824b01b9007614480a08037175481e84771b6214642658544802f00440948bde8023346c5b1400980b6118c008801d0012178430e4009803a006c3808017120a006c466833d00120074483866100b613c447686930fd633a425f84f711cd006e00d801d802217e403f401b8022118c00d861d003a00442fc801700b6109421185c50bc2336448289071162230c34d837f0e95006e02d801b09fa1bda00dc011003600761a284630c460eac0f5401b80b6048c27b86f68023005c02d8009084a108400e80110846006c02985e70bca240c44a88fb0c0e2a6454d81ab033d014e00d801700b6119c02985e10362240c43e889500b218240c9890680b3016c2f088950012108454d89130012108418780b31871014e00d80090842014c1ec8bba80a7006c008801d03f240bc004842100a630e40e88c0480a7006c817801d03a2006c8178011003a07e40048421180a2a0c568801b002200740fc8c05039a0dc41ce867700a6437400d83f300bd014e004805f084230ac0f78899112e21c44478e9105620cec3f5888513c21d4c17d883c8037248412c80170012017c210801b00fa05bc0298c63160e05c43be871700e601645ab40538842016c0b7807d0036096400b8009003a0044029805d0c5e240c05a85e50bc2031c046405da07a01bc12c80170012108405b805d018e2bec2b8800900be108416482d50dfe1c0459386c9160615cc3df8b04818f05c471d8072816f0c4412c800900be10842338c4500e60b2416a87170f7e35ec3c68c61095212247fc8d1518be15c47a24053884205bc03e801b002e002402f8053169e02d431780c7188902d602d80090842007400889030bca178405a4053884205bc03e8017001202dc029408d83f60f1c57a405380fa121c210816f0012125c24c862f00a602345cd805f018f022c1c3408d8ae20c44004805f0842119c5a282c905aa1efc6bd870116aa12a42b986c916a501f600b8259001210840468b5102de01f2046c01b00be016603c805880fb0024210807d1601006e00d800908422ed203ec00908423174235803b00e61c543bd8f7d087e122c26f910718cd01760048421090e125c3c5877b02e2345455a401b8036017400484211765017600b800900be1084243816f00ba01f416a808d0ae2125c05bc78b0ef605c4562408d85da0654380407d884200245cd405d802e0024210862f0d8a2b1200dc009084231a4210800918c60bb412c801700b6017c008801b08a62c1c0b8803b0efa1e0c38b871300e62d5c03c804b01ca09e461c805d0cf23f3c59383bb0dfd0176210800918c6016c2298b070076096402f801100363754626807300960b545ab80e507aa3a5a00bc05b00be119c2eb807d016e005c17285eb00ba0b4c1a381e7048a08243154017821a023444d88990cc202dc004801700fa031c44985a501c216da063c00908422a6c17681af00b502de04684630c46023403e80c703d60d14231861d016e0d6437086f8818f01f4046805b0022006c1d583b70e0213f406380c0816f118c30e867d063a320c05b81ea811b01f41768679164e175c233862680fb005c004805f084a108400e842300b201f40698a99153602346a1807915a9034e03e801700ff119c185800908c6108423387df17c901f602f805900fe01e404684630c3a016c008801b0b8a01f406284fd0e020f941d88315135101f603e80c789ee016a046c01700b600242108b571f62175c00b84210012043402c8127011a17ac6318a9b1532016c2128011003600ec03b87190e22012c07280c50cf6244c2ea408d88420024631805b00be085c02e8b070076339c03b407f802e04340048899110e226c3338e91075e1fc41b88a870f7a01fc67e889280ff016c02f801d0022006c076834d018901f602f807900b61c041f281a7021d016602d801100360fac0634017802e17e408680591212225c17288b300fa0ed41d7890b1166017c1b88add07220b5463f886080fb175c2fc801700b22424086889705ca01f443f820311663a443f887450fd2200c3e183370b5e072c2e687e302da089c154804500fe1aac30a87d70e9e023446780d306e60b1a046c3ef0de2) (q (ReplayFast.packedGroup 6 0x33b20fac5630dfd07ae80f8a090c5e152c2fc814f132607cc23b84dd0b9616fc0f541f38926028c576857315de25146c6907907660a5a0f7c10120c90026004861683d7002470740dd801203720f4c0090c71079e004820c81b7002406d40d1801203420f2c0091a61078e00486a0830300240c041df8012077a0e8c009192d06c6004846c803f002400f41af82622d8a0cac01100b201742498aaf032a027c0d880bb8896173c11e81af202a3e2c05d8e648363112c2fc80271432053c67f8015007e27bc84141af8896324a0cac059166e016402e8aaf1cd6004602e801102d606bc0ca80e713662baa0cac05d002205ac0d781b1180618bc0ca41b18e0606c412c826515ce2fd40e1823d1f2d06c60d88f66839f08f404f82a2835f06bc0738b7c835f06bc0d8c62f16f106be7b38195035709b45cc41998c5e414a008c01116f9063636a807c802305ac005801080f3008c08083030cad00465c3816b00b201e402e818d130e004203ec48700fa0f143c682110ae20f0a008c4870022300c2a58c170d9e34542b98d8d183100465c18199004604040d582110f1a1c5c3b880710856049c3fe80108357124c354857a8333114c243854b1c8e3c9c68a85af097215c436787011ee20ec41ad418d890e124c5738aeb0146152c68a8e471e4e15c42d784b903621b3c7b88aed03ca15cc1d8907915dd05ae02c8b0e80f301e402e8b871c022af203cc07902d6306c02e8aeb04ea021a0b5c05900f205ac0058275166d05ae03c800b00f2016402e8aaf010f09042298cd7002a356203cc059010e01e414b814f02d629dc6d3416b852e0964243816b033234520b5c2971432053c6d34079810e016403c9019183501e60b581ab031a06bc0398719196210b42d78e7f00f2302a0d8ce1715e106be0a78b371432369a0d5cbf5165230045fc854b08fa382c723408780b201740438abd052e2df40048493013e096424381ab1a2a3c9c2298b8305c215cc295891f170a256430d81648357124c04f8023029e2864229810117ae0a8c4d79101007e090c0b290831e822dc2043c05916ee01740438abd031a124c04f845312850636133825b1655021e0438ae882d740645d84087890e2cb45cc8c0d0a963c9c68a84b921f1016602c8caf010d03c66c684531e5d021e0438eaf02d5021e0b58059010e00847368b870fde0a7c0d78b76810f01645bc80870eaa41f403c408796f22dfc5c1816b00b2021c078807916c605146e7408782d6008470f805980b2021c0b5c05d1579016602c8b7880f32df45bb860f170d016602c84930142356c5bf805916fa01e45c3860f187e2dda03cc009146611fc0a790190d9a385c03c85af12fe10b42a48cb10ff101665bc8059092602843aa8a31029e28cc5be8b870c1e2ddc0048d871dc63d7415381e280b32de402c8493014205ac7578b83001200845bf8b7b16fa2e1c243818d0c5e1abc307849916ee1e3468786150b5e070c6a080ab142d05ae1df8059892602847578b7902d62e0c0d58c1318462d8c60782630d5e18bc0d88bfb0b6a016430a85730fae30843a783948363303c35782630c5e09e40e1805113d106ae5b18493014203c600485110042053c5198b7b16fa2e1c099862f0c1e1f945bb878d1b0e070c6b482790e560a9c152906106a604541988d750c72029407889ca82d7124c0508b7d14661204010814f050206ac5bb816b0c46188402885af037600548498ea0835700246de81c320c20a947a086390cb1064e353825482d72dec12d8b7680bb05ac0c9805d16fe00ec0d881ab161e09ac06341b180ba40ac02e816b0362064a0e6c28902ba347a0d8ce95053e06be5c18b7d194a32c43c78ff90f7e2e120d4c68d21f505ae5c381a900ba05ac0d5cb0f00162df20b5c16b205601720b5ce9516fe01740c98b8702d60aa414684810c4216bc5c18b7d0076121c21680d50ede1de4658877b0e261e3c0b88f01043201320b5c03b0d8a1f947cf85d70f161e3c10b821f0e22012c6e584870ef605ac78041a99c3601720ccc57100fd064e02e87ef16ed01765bc8193033201720cfc5150b0505b60508cae80bb2dfc7f98b7f032a01740b6819f1d862ca20cfcb7f00ba3a040b6419396f20174760819316fe326c38787711c5201740d4819f165d06a6839805c833f4074216419380ba2dfc0c98bf5033e36bc601419f97ea067c59584870b9239fc03f825910a5067e7628bf483272dfc02e819f1d8217e40c981a58b92385a0c9c03b17f2064c594419f80ba1b345bb82931ee901765bf803b00ba067c0d281a91656302c381826b1806031e6888de3018d06a6714821d132a3e7a0d2cb79090e2e1c3178ee10f1a1e2c3c787170ef61c446428f011652407c0d240eb8e0e03aa0d2c6c50076121c5978f9f0096043611080cd0219067e5bf805d1d2a067c5bc40d381a63e7a0cfc16d033318bc5c3416d8076121c7cf87e50d8a08843c5878f0ef61c44780804b02d703345be810da156408a02ecf5902d617e45bf814f092601740b68b2b180629cc1d3857b09221b94847810c82db38a4587405d96fe05ac02e8b2b17ea300c53985f9029e124c63c83a701da15ea02ecb7f0bf205ac0b68b7f0bf20664243814f033e3fe424b857100ba29dc5fc8c1918f2038624880e1021e421a02ec14f034a1c5402e41a596fe) (ReplayFast.packedGroup 6 0x7e60a781eb82de2c820a1c0051afe057c657802908fe124c74384d50285076e22982411e5d06b623f8515036106560a7816f8d9a16544d88e170dee16f479a86e109a63aea0a1c453020241dc65190d0822f16043668f6f13621bdc26281ad1c2d02d614f8f3b089602d437584c7092218ac31685df0dda042c281855f0a0d03c61298255054e0a94165400582de03c40fc8205050e08c400284870022065458f8117162630cc58a8f810f4a1dec120814303b5065608b89ff1625045e24982a903d500160088b0d05922c4c2438b110af2053c1688b1f058a0a7c002878d1d7d00160b48511025a35dc39587390a6e39d408b8603000a0652162c44b0af2121c20f851309be040416242d1804e284c120844b0922371479d86eb0dda131c10a8f8b0026396c6d842c9890e144409685791e260b243c68b1f1aee1e7a118c20503f205bc0788011162208c458b4287802208142bc81f902de03c42438aad1622409c118878b050e2c5a162c4d90a050a1e682877b01ca111c78084d920e908160b780f1163907e60b78b2101e30a1c102801101e20b140fc42cd9e5e3632165c10b22010b1e2748fd4858b0b1416382310d6a2e6a118c5b504610b1e35a8b88858b121c30882c50c1e0b1c0a58ba6858f0b14307825f090e18443178b6b025a2e9c0ae827d131d0b162bc84871e260b142438611058e0b2624385791e261e34285878b0f0a1cac308812d02d2157482342c5890e184416282c796ca052c5c542c58f1a35dc2bc812d0a2214dc3558d8d17290a1e75781f8840b3a54078820503f1083635a8ba4840b00445dd84870462409c2d7878d0f1604043b8877b08a617a421585d709720832078c1f900222e4c74a8bcd176e07642da8241209603c45e541f9802208140fc82871d2a2b12161c6af1ac10a1e01d90270f161e3c3bd871102e2175c1618287009a085c74a8b9b005209cc14f8cab0dba0b64314846108d21a94206845b01060d8c76642c39d2a2e32160c4b90a690ad62488f251aa1089e2b690310acd08160fc8e95176d07e60088227204e1e343b881f9056a32941028ace857305a44ee42b5a04e1e3c388878b0ef61e343b8857905522afc074c03b1a0a05c402680e90859089e00881f9090e00445c98bcd159616d4652803b01aa412c3b780e517961dec248907908761b946c68589081a137c3ac41f983f215e4813878d0f161e3c3bd8711044e092e3b88487083e2e2455f8b97147228d401d8d05085605c4026842d01ca12e425d821b0b66344c0368b64844f409c3c68771194a2b3c1438ba483f32e4c0eccbcd0c1e2e820b7c16f044e07e40088e6b1d16076458b4219801a3aca0ecd027090e0904229814303b107e60b7822703f2004412582190076409c3c5878f0ef61c440b885d7009a085c1788b1684970044113816f03f215e4023c047155908c680d902683f30a340088c89046215e4813878d09261d543ae895d03f108c624090271d3a1e320ecc78d0f161dc43bd842d03b210f2113c16f163a004414684810c4216bc1138c89176d078e24881e30559089e0a78481209608c20b7c16f0022089c7358b171cd6092c5cd42ad89223c8c1b081b0852b04e43b28dfe8497092c7358295029e39ac2bc8a5104522ee415683bf16d50ab609c84810a223574155c73105021f1a114c48104510a563aa8ba6849739ac5db4227844e0a541258f59156a0a1c59d429596a62adc59f8b47088e171c64d870d0ef633dc0b8429380520892143d0271d7a326a0fcc28109020efc0fc8b6a84973d645a242199eb22ad20b7c01102de124c10c8b1d204e1e343b8842d013e114c2d7857917ae00d42f485d7034508660a78481043215e4813878d1aee1dc4216842b0b5e12e424f8621052a1aac10f824b0a6e142428881b1092237fc5b9424b827229f210cc48104323fb4118ca6104522f2a0b7c011044e053c118816f0af2092c0238ab28497409c3c787110303326c556416f890e2adc51481810e1a1c443bd878f1e023fb410884df16c215c40b742319562074c59f42298922043c0d842278052124c112c0a11c3d087e6898da506923f3210cc4810f1a1dc43a8420da0ea10e2102c1d3002107e628887c680db01b475a4181968e2cfc64d8ab6824b04947cf416b8922423c31686eb0dda33ec127405d89220602008c01116fd00262298f210216363408790cf0012093a02cce170b5e3cd481c840280230164008805d02d6021e243808683e701ac0f94087889609040808cd7010e004c01a82591a7a076c0938e150ef907ce3188ff10bfa3e420edc44b1bae13640808461195635cc2814195804e10d426c81010b5e076a02ec011088e341c02c80111bb201742308caa80bb017402c80111c362bc414f8a0902d610d426c85e3032a2ba4882827101e60e8436e419595da04ec35786310f7e2bba02cc19500ba2b9c008849300b207ae04f81fa832b065402c801100ba07cc249809f0176124c04f900b03f2173c0198487088e07ac230843283f302ec57841f3802236b40fc81950926016404f8011090e01740fd81f28403365430a41fb804e111c6ec84d9086a040467f82a308c230a401f80410bc603147918ced07ed07ce31785f90a9607cc4c941f98926016404f801100ba053c7ac8dd9086a2bc4540846119fe0a8c01f8bd30bc6))) (q (q (ReplayFast.packedGroup 6 0x1bda15fcac51c522e3215dc21705763e8c03241fb9b5a0b4c16b81fb17420b940008447057e2e9473084790b8e254c26b8433001e2cc40f18ba2857f111c2b9850b05c637d415f82591cf21eba171c03109b203f47fc85d30f1a282c5f041fb83f60b4c171849b05cb2b9400842e397260b7e7148aca85af0b540fd849b00222b946168afd018f09ac01d80c685ab121c0cc42d380c62c5c24d800485a3059c81042cb8b2e114c7d742c98da2170a004c491021e00220fdc063092607ec24d809e801312442c487bf1a4600220a1cdc709be050a162c1071d490b061528d34828711042ac85d702850afe23c85c712a628ac21742a1852e250a147c78d0f1e1c5c3888073056e0132143c49b0021092e2079078833309940cc423f9bba3a12118c50b0ae61bec7c842299ff22e8a112c0a11e9d07e6248819303610766736800f051a38320afc5790021033e31780ce80c7018c6f5806308fe057c0ec806302be11fc3b081f900c508360cf8bb883b31d840ec41f988fe00a47d981d283b301bc00241d3847e071681081a19a32427a069c29f0dba07c431440cb805239540a8822480db42dc754406380de001c0658de10902118404280f900da0544014806314d600042b881b903660f7c069406394d600040428a0508a600d403181a30bae33b2069c45300c5032e03780071bca01b4000806f000e054406581a119763c1c230846501a6074c1088ff90ae22f3c6bc81091a521b947dc86d320610686036800100de001c0a88029038a08442b881d31ff239545e790790dca068420284150ad6336c27482130f7d074e036806f000e05440148e55179907160378007019601b40a880291caa034e6d18ace819701b400080cb1d2a2edc5dd8a511ff208a45dc40cb80da1e3c3888e9517362b145dd8c9b1f062e3205dcba5159e326c5cb406d80de001c036806f000e05446f380cb005201bc00381511d2a0b8c05d8ac10bf2054401d8b9b148603f40698ba30ae63fe43c6878b0f1e1dc43bd8711194a10ac216804d049612e42d7821704f238aa069c4910b161b9483c86d321d634d205dc0cb005201bc00381511d2a0b8c05d8ac50c1e280c55f8c7904f21d846c381c308ca0a9415380fd021a034c1818f5d0c96030c2e68eac821b3e7487740e992c23d72069cabb1586014435782630266264205dc62f1d2a01bc00381871a72033c5c6806f000e061c065862f019e121c24c878b0ef63c0426f86c50f1e1c4401481511d2a0b8c63c82790ec2361c6b48a4d14a211842328299054a034c5dc857309c202ec5d390970c962c9205dc7931a561e346878d770d5e098c3e680bb0c2a0afc2fa866f0f65034e52881c305c633042c585670ad207c47d481e8819f121c24c878b0ef63c04362878f0e2240140868f9e81973a542fc80cb1726033c0ec8c48819f183c69c8b0281771abc87987cc80db0544042832501f200a47cd8453135d001e002800701a601b43f79003017501b60698011019e001400390270f1a05c43f78771090e03a42d78b17162610a4308806d09722c5481d8b0c81d3121c0748b1282e3380459040d38022033c24380d31d7d03a63088f5d1629034e0088005000e033c06982310f1e1c443c5877b0f1a1dc42bc81cb090e2ab458b80e9200a184403680e5162a419458640d3819e001400384870022053c5098aad1642074c58b8953086e1aac0e284b91ad604e458a40cf800a001c58e4079a0f20b3c3df40078fde001c6af8170800f034c0088079000e053c067862f0056290c13c81c31b0e41841528f4103d2036c7ea40cf847a053c0678b9b047a121c3088ee3174d033e2438ebf0f1a343c6bb8579019e350477181f8819f121c30882c900db121c75f878d0ee235dc2bc841f025a144403685370c0210b2003c0d3002201e42438ebf000e1e3c388878b0ef61e343b88d770af2121c30882c30a2229041624007890e3afc3c787110f161dec3c687710e5635dc2bc849304f235a4050835d06a641f41508127000e411c5618a49174e29146aa85350be617d478080cf192907fe2298e6681a73fd40694171892632b2069c0790022034c3f7823d174218bc3f287931a56361c14c8089050d034e3f780cb976e121c5658ba10c5e034a03ccff50022053c147857903963e0c5dd90270f1a35dc0b88acf047a01e45d880cb041901e60ae830300f207fc87b82c116e9032e11e90270f2a1cdc3c5877b0f1a35dc5358a6914ca15e4243841f02721f841f8816703360394065845320de086401a803f0082068c21d82cb16ea01b4288853502d216a429b86ad19290b2e0a2905d0ab626ac1ed833082e3409c3c787110f161dec3c687710af200ec074842b02e210b402684bd21090a3e7c18bcc83f316bc0fc8b9880f30514147807885933b8c0158b6914960514055855b03861d8400f84651d1e35d2162c579090e124c05082a10c220b0c5cd8ac1147a1432150c2a120fa2e9a150c02b20fa2b0c8458b68850f3b8c5d64231a03e00120fcc6af0c1a0b0a0a1c6d90c5100160088005028607e46d68b1683b7076c6c6413d88a604f2102cbd31e5d07e60a781f9040a15dc2b88231163e183c28a84911aa22c4c83c819f0f7e104c27482a084a7039439f4231943a2d043728d8d033e124436486bd09ce427432e420584221e343b88ca51621) (ReplayFast.packedGroup 6 0x45098b1d1642402c58b85a11b463fe40708b1e828700440028063090e2c4c5568025047a041c2298065006a050c31787e50f161dec6e4843a8287001403181711559041628890ac81eb3b0c00240f3a03e001206ace010009021e0d28004803711e40e8400580c6006c0028b10802f171c23c84470866003c73084d71662078c4a94005810e006c002818b002d021e043801b01e6035401d8063163e2c747fc85730f1a1e3c0d187710e22175c216804d0b5e425206ac0f3010e005c154801b000a40f403181eb0076121c65285b50ede03543bd80e51e02137c26a8ee481e7021c00b801b000a03cc01d8063090e2c5c58f8b1d0a163fe42b9878b1a0a111c3bd878501ca0a7c0a140f381e6006c1aa800481e7005c00d8005055240f40318b171426165c22384dd09a2172c2df85191a9a2f62063c29f1c3902d607a8724810f005c00d800500c601a4556405b8f72054c079403d890e1c5438c877b0e2232c47be8c99200a10ac2168203067e169433787408037005c005803d15ca006c5c68dad172500f61438b8d0037005c02d801b007a021c70d8ae50022111c05a879d1dfa3d445ba40b595ca004401d84870e2a1c643bd8711129d021e01d8487018e2f346fa825900e6344438a82170ef63fbc178403d80b63d6400b801b00b60a1c04381371d8e1c5c3c68715016a2b3c0f9803c816b111c1208af9055240f405a8241026e15e414f8105179e09ac77485af0e5a1abc16d8bae820b121c2bc844704822be40138ec70e36329c38a8785055240f4082850b097210c417c84611b89021e0438aca80bf03740c1405b8036017c02d4195848209d414f8e350dba0b6400a800f07b6085202fcae5176d016e00d80170022017c02d8267130a2e9a02dc05b0021017e02d826b1775016e0348ac5090e01cc38a87170ef61e347be85d7195612445db8ff91771006e00b801b04ce09ac12c805b08ee13442238431001e356202dcbbb20a22e9a00dc05b0036065202dcdad00e61c5c3c687150ef6006c0088017090e3fb402d8f0109be083202dc0730e2e1e347f68ac503b6017a023c2a9207a09040138af91009006e00b8ed3003500f64ff8acc8037005c034803d0076165c1548487082e355c8708f450d7a006c5dd879d0e2a1c643bd87111e02094c025401b8b2e137426884470b7e006c7128dec807b36b4562401780c600f45898017007a2e2200bc19f00b6011c01e81fb00c60044572807d15fa39443cd825904ce1c5c3b88b9900e210b409380170b5e3c0c310419f83f600f4023805b033e099c4c28b98833f121c0c0cac1021f01cc38c8cb1085a16bc38a877b211a032202dc047007a07ec02d845300fa018c087825904ce2e647b886cf0b5e188c72c81271e06005a087c4871a2a3c9c039857109721c5438c84ff0ef632c426f842d087216bc67b405b808e00f40fd898514da2e6425c82671e4d011e0fd8703174a00f6023803d00c62c42023c1fb007a016c0878005033e183c00085a1030210ac25c82d3008e0afc2488d8d0dca0ad435d86c70c4e423c67c42bf80c62ae415f80fd2141011e0318573008d0b4e0318b1c8303018c3bc87130301067e30780ba821f183c03f405b83f6183c01e800500b601fa05dc00102dd016e307800102de02ec3c6877100b502ee03182110ae2041c22985d1163a3fe40048b1e80ff018c590405b94f210aa01ec1fb007a01fc2438199172e02ec130805b15ca00444c28b8a80b7016c03f8b9281772afc01bc0730e321c4438a877b1e4e391c3378487033200da03fc03d1c52016c03f801115ca2b2a03fc1fb090e066412e803d1ca61c6438880bb1e4e12e438b878d00b60b7c7fc84871c5206640008a03159a03f4248810f0dca41e474d87bb1f721b4c20a903080b7016c24381fb033201f45cb405b807a121c0fd81991ca6097438c8d150e2215c403f80ba807b07ec0cf82d3007a00445728b92807b07ec0cf82d3090e06640838453172600f4108878d0ee242fc215403d88a6041c5cb90bf020e114c2b885d1000201ac243841f201210ac294876f0e0a1dec6e08f2909be10ec21c803d0bae16a42ec85e90f8a16f402d86970bed0b4e243819904ba394c38b878d1a2a15c479384b905a6000417380111fda00442bc857108a626240048bca85cf3c9c2438a151a290b4e5e690271b8200420cfc1fb033e0b4c03ec6cd00f90b4e2438199172d067e24381fb0332394c12e87171a2a391c3c685710b5e01fc79384b90002370c0088fed179e405c83c819f0ece090c11983df20610b2e786903683a7397423e8c1f03a50afe2438c9b1bee3c020fdc1fb05a60b9c5cd8063090e124c5278b8d057e097422982cb0022027c176805f022e36347a1894285db293c2bb899302de2eea165c2cb057d0b9e0fd8b9b05a607ec1738063090e0bb217dc5af049d0b5e2b982d685db114c2498a51176e293c5c68e5304ba1c7438a871b0e2e34ac3c28733194e1e3479082ed0c5e2eec0048bb90ae6142c16b8011013e04dc082863109721aac17c86f907de066c17d80e50c5a18a4033846117e50bee1f7829907ba353c15e42f988a63c8436c86e70ab2042c83a42d78a16114c08385a105ad0bb65278a5108a63ffc7c88011058a2ee2173c2bf17350b8e66d8ba285af371c6f684df0972156429986d90d56)) (q (ReplayFast.packedGroup 6 0x10fc802848b019a1e8a044c0051c522b22040ce291419007e00f807f800a2e7a00fc01f00fe00fc040800514b22974070408180de00140e78b9080ff007c002906f1721007e12e8e6b000a022400f8013007e020403f8bb48103114c08080e280ff114c0808023000a0a9c03f831d062e090c84185f10b5e100c25c8a070181007e03e808908a60404011906d0f96085c05681a9000a01f472980890e36329c040871d0e7a0974836821717ae008c0f28101178e142c07080a9003e06ec0ea82f5017e031409381a7097214e43558e12810341b411984530f96008c0f28491010205d42748f23064e02a405a40ad9ca61c6c653871d0e7a0974002807f0152007c0dd824d048e12c40ea85af05ea3e3430f80bf018a02bc355812709721b045b7408988a60404011806f000a027c03380612202090c01f807f2182094412b827f135e05941b58d75041643ea03fca5d00fd020622984911e4601fc860816a80ff29647a0407d800a2f12031c6ab1ce214e2026c5c90b8e30da01ec4810102022c0a081d8806f02ac00f40199d3e10b2002c0f30009001e136826517310016003801905aa00dc00287ef1735006601b8bbb0032018c24387150ef63df401d87190e22013410b85d7019d006601b800700e201cc01e8bbb04b2049c01b8019000e01f4686801080fb04d45d3403d800e01cc01b801904b23ef45dd4037800e00dc073806305aa121c00c803d0f36004416481ab021d00f600380e705aa001438b877100e610b413685af1eba2e6201bc0370016001a01bc07d00c6001c01b871700e600f403f4037800e00140e584870e1e1df43cd8c99200a3c047be80cd067e080c01b822301d61d1a01bc487000e1e3424c870f193200140e582b7006d01fe5d88261174901f6003800b000e00640c68063007600140e58ba5024a00dc15b828f0316326410881270da21c3c2b88eab0a8d018e0318ac5000e018c243803d028602b4567403d80fa00660a1803d176e00f4003801900fe04ec5d3407f807a001c243807f00e21c5438b877b0f1a3df42eb80d5011202cc0f982e281ab01fc003803b00e21c64388804d042e121c38a877b1efa175c01e800501aa39f463540d5800e01fc24380710e2e1e3401d87190e22013410b87150ef63df42eb803d1ff2033c66d8c6c819f39f4002407f807a018c562403d8032001c243803d00fe06645cc813b174101fe03f803d0032033c5d08007000a072c01b82611759033e00380050396121c572813b019e04ac06a8b99056e14b46db8c9880ff00f400c807e815b0664560407f800e018c565813b158500f60038063090e39643f3803d0332181c0c0403d800e01c40318005039601fc01e8aca80ff018c07a8acf000e01c438b878d1ff203d40008063000a31e450180ed159900f60c5803c8033001c0028019015a02cc0c8813700220b5407e807e8323001c00c80ad0166121c76582d500e2004438b878d049608a2059c2d5189102b600c8063000e121c0cc8ac1174202b407a4019800a00640c880b3000e001409b81310022067c7bf8bea833f265c00241918032001405684ab179902b6003812700c600142438ae50262033c00882590f2e1de43898d89015a03f48324125800a072c09240d5874e001a067cf270a5a345200cc00501aa0064059c4ab18d50066002830300c6001c0cf80fd02a6033c0618019097202cc03887910e321c446c48291032102ce0598b06833f0b940034191849631b206ac007000a402472c84b90b5e03548578010807b00dc01e418b800e01c438c87110fce00140e5803b009a0adc01e40f5800e01c438a87170f1a1c643888e5907fa402206acae503162f32031c0050fde018a043cec9032101fe09d813100fd018e00280d5000e018c043874901ea03e40cf8ba081eb004409b8ba0810f018c0938005047a03540438025000e03d407c8b9b033e2e840d18b9904da04bc79390e516cd068e84c8f4b04b23fda0cfc13b0262391207ac23d002204d407a4063800a407c06a800700c62e6c53c900881eb3b8c5cc40e394da371c26487bf09d5035600382d5010d033e18181531e3d018e00280630926073a044c62f04ca18ea03ec07d000d021e0a18005203e02240434041847a009422981070ff63c6c020840705fa0d42044c0d5000a08f40038ba501122ec4130828a81130014535800101a1021e06a8bba80ff2f748328b98800f001c07a80050fde01fc0438063162618bc00380cf030e018c249809f163e15dc2ca895e810f00143f7807f0922021c0678063090e2c4c31784990f1a1e4c3c787711a561c440718b17162a022414c80e900c6284c002802f000e14540678187029e332405581491d1e05e40cf850f1559067e2ad8d7519960cc2074cdd31a91038e0318007019e061c0a78005099a284c63c80e880ff01fc043c087000f033c0c3800681a30c0c01781c304ee2c8c4e78ccd03820d7c7a081e91aea08b406880db01c5062e1488f70819f033c0a1c7ef0009033e0318b130286121c0cf8ee10f161dec78084df0f1e1c443c687710316033c00880630b2e2c5c2159005097236ca0cfc0631642021c067418b81ea033a070c453020e03820b8c025047a041c2298065007e03865368dc7058a4322067c00500c6050c0708b13019e407c58b40e18286001463c801100c6) (ReplayFast.packedGroup 6 0x1abc161813907e21dac3d6816700c61d8c1cb835320b902c65c08b9104be114c05f80b104fa052c0bf8b6f025a05744b440bf97022eac1f8876b0f4e018c07280be817b1b9c37b40b380d6021401085a1020e114c5368f292202024625a809080d701ac06580cd0c5e1224132905280d72c6c5e2806b0166073c04f8a5914ba02f2059c08d019601ac059826500e61c6465880c7172102ce132850b01a601845d585a10165034e13280730a161c6c653857101662eac09d86af14f214e2059c40f16464384177817080d72c6c5e2808d21be0234065850b04ca01cc38d8ca7083a01ac38a871f01a61c64658809d01aa048c5d5842d0bf602ca06ac41d00d6099403987150e3e034c2f985f50e3232c438e87631e4e10b425e84bb0a5a14ac2fd892512ca25141de8bab200e258c341870b1ded034e2858ff119161e22046cbb5007f023401f80cf800a2f0a046ce95007e0234066c0051631023601f849b0196122400885771325019e747810c807f00fc5e4406182763e4c09140498a1604dc2ba8f0e807f3a5424d901f09b200fc6d68049019a028c2238dd9019611944a1829706e23bec031817f125e24cc1d7892d05fe02341db89350a622442024c0cd088e2d746378c411612321401d821d0e3a1c6439e871100920394018843509b216bc28181dd20d205ca01fceaf02023b7421a844b013e019c2f184d90896009c030803f220210c428184610d1e024432d8ced2121033612f82651679032e5e380051781031e53c8d82817f00840a280ab1c86393412185aa817b2f5c1518015007e27bc5e940bb8142286a059c277128902c60a58062815f027c4af40898e4602244e880ba81132554157894c80a307440fc40478896011a00fc0f7219d006e1d18c5a802f0ccc17b400381121aec36380b30006007c63c85c90bf202bc00d823b045e070c13d8dbd00a23e347088f230cba3d0400b80b103da07a406d811f017a12da00bc0030b9200bc00b401b8006172400d40bb8562252a05ac0dd030902ce2558002815f000454e40ad847235d40ef40a9880a10540838f1a8123036c2754089800609ec7ba406388162e02029cbb916fa05a45b5404d89b6030a00dc02f1c6d005e0e1827b03f900261f683e90c59000e0018755002e000c00480ca802f0134001828d0052051469340038006007c5de40038122000c00f8b8e8007007c00d8b19177e394c38b878d0e3232c438e873d04ba17e40008009003e2b1c10e80171d4e10ac7fc8d110fb216bc25c8a551782000c07281d505ea3d8459880ec802f007c2fc800100a62ecc00b8bc080a73c24729401b803e2c6400d8c511c36002c62f401b803e2c64029801f1632006c044801f0bf200040548efd0262144438d8ca700c6005c5d9406398c2018c4a940a997ce005c5f64089803e014c00f8bbf003e15cc2448ff91a2a1e3412c87171dfa37d45f3401b803e006c029c00b1739006e00f80530112311400d8c528113007c70d8bb280a7007c244808918a231142b980528113007c0448e1b18bd02265d985730912014e6fc8d14806f008c01b4009803e2ef4004801f0022014c2408e8b00422e3c5ce8089178215dc1408e550c46049c0548bbf02c6053429f8ba916da05fc12d82b88153120414086230d5637fc3d787370eaa0efc5d48d5d16d902262fc80010111014e00485f90002007c52a845300a6027c054827f01e20d7c5eb906b054502a62fc800100a62e740b7801117520fc458c8135171e394c38d87330e3a34ac12e845314aa2efc2bc819b01ca30a40339101042e090c15e829900462f5c12b8e431aea0dac0b240099c42074c00440918bf202ea004c01f012239ac0048c5d003e2d6461d8c4f04ba3fdc5364009803e2e3c00f8091130a2efc58c80a900e629542fc8001001234fc5e0871b194e1c543c282d68123024406340a984ce09745cc407f805e0c0c0a980ef1e3901f609d813116d101660ba82c6807b2ab40058ac4803f01643aa8059003e3a2c01e875d009900f602c803d003d016602c801f1c36001400f800b1769014e120845315f20652026c29f04ea034c36e81f11b8a27f47088c5b2059007e0268f83003d013600f8a1f009a0a4c00f404d80fe007c24087551bc201340a281d11d62083c02985250a463c9467d849f043e19dc32e84531bf9013600f804d211e01f2044c4911e46002203ec4911e46120478582810111013600f804d000a12046f08755069e2eac03e8bf116de2e045e381690aea0aac7cc401f803e0162044c05d19f6188202cc0051635013600f8005203205bc1408a24803f0164026801f000a356c5da405980b2013400284531722020611e8fac80b30204026801f04ba001452e8a5900b10206026801f207a05ba026c005173e013412e808900fa00140548e290102283c02c40a9811201f42fc8ec117ca05ba026c005011201f402681a515ed0136026808900fa00ec23e80050bf21cbc5d5826100e603247238f270e2a1c6410d866f0ef61c443da9005087e3df40668e72809b022403e800508fa3b040268e23186d02260028f59011202b456480050bf202bc0e1827b1f0a172449e8f7506a62eac355813b01520fc44e140af800a2e42054c13b04c20ba480480c9211202a2056c005176902a601d80731e4e032438a8719097608843bd8711087a)))) (q (q (q (ReplayFast.packedGroup 6 0x11e0168eaf0199009e2498003019e011c88181c7002a03540169029004e112c1208af92001011e00280d9016200b43f78ba9171e04ec7a680470e3600440af8ca71a5a021a070cd5b177d0356138835f0db902c60168e83019901d6317826500e902a6034803880eb15e47738fb680e7098c039402d892602c42fc807501520aa4016804e80e7184409c8728805b01cc0668075000a2ecc03a80a9055200b42238ff500863cac18e832d048a2be2059c56f18f2131a039c0b300ea02a4058826500e61c7469580b100ea02a43178394816701d405980a8815b124c05640b385520352048cd87187901d606980b3055202d403a80b30162124428a8005012203a458c40918c5e06646ca845480eb02cc058862f09260aa40698075014200140088bbf0122038458c907d19722ea203ac0b301a602c4071803f0b2e12440d6862f0926001458c819904ca3c9c69780750972056a074c47f0361038e06980b3007e00140718bbf01a602cc0588cc102a200142498b6d0a9e18bc12586e520f236345d48075003604cc77f89a313aa046c4e940e3816202cc0028bbf000a2c64070c62f190a0664132871708aa3c9c3c6852b093900fe1548493007d034e24980028167014c070827301663b3c07040b3816202cc054800513fe2f0468b85b501a50386054800b0199036e26884771bb639ec4c040a9800a2ecc05480d99b5a02ca054c0a900a503562498088816b124c02740a9816a126c054406184da0182069c7ef171d02a605480b0817f00145ad40b18926001405640a99d2a02a40028b19002240444ff8bc08153001458c801116da3b1c09b871b194e1fbc5c7826b016202a476540b1800a30cc5d440ad80062f0a054c6af1a5a1254697408d92ae034203dc6af00bb16d46c1805d0eee11746b8405d8f56360a02cc3db07be418a028c26104ca2ec2026c265080501067a08ccc807300e403d80888073041c044859100a200e42fc80010046016484784530ba2023435d8cfb049e1ba420290d4807300e40448051000a28fc02c8a8d01c100e604480390b16112201cc05d011203e42c88153081e06d40bb817521c200e4026804117a6114c2d5405d80ba03e402880ad01522ec2056c05d01f20144056800516b609842298ed9054102b602880f900ba02a63178ed901c502160b38dde80bb022402c85911982124415a805d01d21dcc01c82c080f7164404280f902a206e4207807a80a3014404280211f360144044807b820e164404280211af2289c65d8cc100b205440bb8d530372042403d8d351ba20824103825719c6392c37b408d88a6384c05e8bd30151014600180510112124437287bf0da60a9c0468767201a02b2046caa5011902b60ba858b056a028e69a8da0811b162c15a86e50ee61054875833080a3149c028405d834e1dca028c0890b161124044858b056a120c028805d02a600e4068405d8112120c02881c3092206c4660858b032601743b981a71d1901760448491198203a415382a500b2162c15a8107007202b4208845304310136183804c80a301440a98039092206c402c858b056a1efc7a0840703ea33ca028c05d0b16041c14b895700a2072415684db1b710226001804e80db001462a405f80a62e7a027c03f009e014e0028b9c809f2e7c01fc03f00da02fc02780d300a605b4027805301b20b240ac847f0ec20712029c03f009e01b4069808d01622c5c31780a300a6017c132894504ee022202fc62f01c6070c317805f00a502c602782c901a60274046804f01da0274317828301c50236036808c815f2504404893680a705fc029893080bf017c664406d80da033c02780af08fe034c058802b1c7e0892058c0b100d902be03680d50c5e013c0658595015e15dc00840d581aa027406d804f050603b62cd815509aa03f46678501036610147ed40d581b6035402740eb80261fea06dc06d0c5e013c06d809d0592038e14b8b391289036e72e82c9052e18bc59c82d10342277a036c06d179103662cd8d6e80db013c065806d01a602846578ac91636099406d405f8a3600bc0a48e8f00bd0226090808901b20b72044c18310160c641f4808880db034c02780cb05922eac131806d1c7e2b2458d80db977a122c087404386460c8402181e481ab166c01281070ff6114c00a806281a704f402740bf98d201ae0028c62809f01ac02780ce80d72f24027c04f00d600fc05ac005176501ae035804f016700145df406b816a013c065862f0166107403580bf014220c416582791b9e25140938603046102fe02780cb00d602cc3178f910f1a1dc4002857304f202fc0ab8796817f18bc5d482630b42278a05ac04f019601ac0598edb09120044308823d000a3b8c5d440b3809e02c600280918c1e2e3a027c03f009e2ed2031c50701221412027cbc5016201ac065804f014201b45c08dcf02ba05145d580630ed501b65648b911d322ef2027c06b009e16840e18a5d14b200ac6c382a7054a35a407d806d1756103c0a580b502ae06d2036ca5914ba03ec1b88c790b42054403684db099233644e686f6809f032c0588ac91722087412f8b910b6a2b240c38bbd091600ec6528ea1193a1dbc3bc81bd037e1dec3898f011efa013c2718335217102c65e280cb00d600fc05980b1017e2eac52e8a5901a1031e080909a817f2e042ba850b04c6) (ReplayFast.packedGroup 6 0x19c6ff89c90f4a3fc42ff898d075e0ee44ce4067938e271435586090e0202f44c6899f075e2672007c47509462c3c2ba8b13013201dc250800f0d56019c1b8870113f20ec41d689e313d6097c3f14067961e15d420e85fd028e2c64586848b02c6144a007c5751bfe1eb43d287af0e7a1cdc0338b19001e23dc7f885ff0e020ec44f2400f87520ef412a8b23037600540078b11057616d412f81d680cf27ec1d483bd13c62c8c12f8b10808311c4232804102863bec17040418276049c03b84a109461194020807d148e292c07e80ab0e06141c1b68b8b0992136c32e80670b8217742d6404182623e845168a2f0e0601045b2407788de11c423a8465176e2c5c03b813b02622e9c77d8b6a80ef11cc2378bbb00ee2df423a8b17012e2e6c642871b194e04ac2388bb701e62ee47b984b91daa1aac3578e13081e2e9a079c475027d01de237847508e22edc0c380f30aea2ee403b8079013101de2378475162e11cc5dd80951736099403b871b194e1c746908471176e03cc2ba8bb90256294452784a11ee6007c25c8d950a72117400482fb0c2503ce095846f08ea2c5c2388bb708e62eec251813d0d561abc5d38149012a2e6c7b984b901e505260c39113013104f6095846f08ea2c5c2388bb70942128c763871b194e1f4429d412b88de11d458b8471176e04ac5dc850b027a03f45be85751c0e11bc2388bb702562ee42858473177611d458b84a301fa2df42ba8061174e04f407286ab0e020fbc206819b17361cc41328e14827b04dc07e8b7c825703f42378475162e11c45db846520f235941f78b7d026e03940b381970e621c5c763412388ca37cc3dd40f38d5e2e9c35582651b1a1c045dc840f00922df2063c021004d01ee0dd8e5f1ec101a6372804e80730524079891c804305bc008816d0042031c0b6816f0022114c0018069019e011c0278f2b05990086010813d00d500860698003000a1abc034805f0072021c1f8826302da05bc008802108a6040410c807b0972141c062858905ea0a54065407b88a605bc0088f69016201a401c80870272000c002807b00ea013c091812a82df01a4037809f054605b6121800300d2011c0278cdb0f7e007c153820a80d301a40a7c003000901a603480e78fde01d2034c6b5002201a407380b080d301a46ad806a80d31ad4008826b00d204dc03b871b194e053c0698f8102d727fc065414f8d6a00441358069026e01dc38a8c8f000330cc0a789ff015a00041a99045019501a60348086813f027c0a2809c82c7137c0a04159882e4352019c03302b102d632280b481d311cc074415fa2223f0c886415b81ca3dca082c18f195204120acc5cf1b2d054e26c80fd0b160f9a0a7c2710db905362908688817711ec0e680ba8297148424181b0828b29bc01c4143826e06ba0a0c59d222202640808c24827f3e94232874d14de1efc83c822b0f7504ae6bf810108a608f410c909b208604966c690790dae262c28f8d64824707bc02c907881bb3cb406e817c8243441c36f8d64820704040118bd31e36040c2d5411f9fde17b208ec003023711341798002821f1134070410d9b3e41e2084cf791f4a11d404c4107846a3df207dc6e509221b4c65a907881f30fc4357839681ef09e4621899081eb025c2c74041805e01fc0e182771f520102076cd45123500de05581471e0a3ac41b280ed1fca19440e48d8b07d200da02cc029015601640a28bee81e7146c0a480ab1d1e24546c0899f1e3e0a5a078c98b0ecd0026376848f094600246a340ef88a23c5201bcd75006d03b6055814706ca3ac4137832f06520472074c5c91c4501ee134807a81c7071c14d40e19a6e000a06bc5d101ad019e09f806681b316340f086e9049d03562478002800300045f840d380022eaa068c00114b5033e0008a5c819b000431a40bf800215f205ac0010afd02c60008bb4815b00045b7408780022e0203ac001172101ae0008bc4808f000452c403f8002295a016c0011779009e0008ac88023000458d4005979200060698493005a011c154803900d601bc04f8011000a000401f8027004a08f45519079010e07fa035c02d004e08f403580c7005a08f40238c3f007e114c6c685f10cea01b64e68d68804f011c01f8011005a0014080845315460004013801f0b12141c26d85ab17a612444fb9078808f00440028c5500da002c023406d802201b401686b500d7004405f4047804e01ac008c0b10c5e00440238075190a1c5c3c68f8f0e3a348424980ad00de0aa404f8265000a00b45e080b51d1a2e3a05ac5b5040102c605880050fde2e72058c04700ea039c3818b888023011c03a8011015b00b42498d250071024600f82051b1901d600280271765011e0238075016901ce08580d6808f00b4249804700ea00e40a78011019a02b400280910162295403980d1175101ce2bc862f00e502c6249802d0072053c0674091892600b401c814f019e00b411e81cb000a007c83c8ed701620242067c491005a114c013801f1b1a41e43df8cdb1e5e0d2c4fb8212815b00b4056823d0922007c83c86e51dae18b4058c9c11acd02b60168493000a2a342298039029e009c00f8d8d20f23cbc5e9808787ba1efa03ac02d0d6a0332029cb1304c62c52023c13d0059009e00280ad008e124c0168027007200440298075000a0382029c02700a5)) (q (ReplayFast.packedGroup 6 0x2b1201ec03f159e00c41328ac0806f00d40044031807e2b3c01b8031008500de0638035088a00f2018c9ff159a00c455e85750a1600dc063840d008a3ddc01a8009026e031c2518d3b1c0d01167d580c68063031c01a8009007e110c018403793fe2b3401a8009018e2b0c0228acb0a1604ec3428575006d011606380451fd22b12022c03500160022021cacb0b32031a01fc11b004d00de6ce8abc806b200406340118022363c09f4031959e349456240118022092c0694011829e004400480350276162c01f80d1030e153c357818f0e321c6c6588ca7198202b428881050a7200c41ab8037016212f425d842d0b6202d201bc037006a162c0088cc1015a00c41a980090276063c38d8ca70d5e144429c84b90e3a1cf41368371008500c6004813b031e1c6c65386af0a2214e425c80fd0e2a323c38e876304da0e641cb81151aaa0bd41f780a502ce03140db8031013e3494058404380ea03f42fc80a9004e0044021805f052e087403d8254808700440048d2502a602c201bc4910b16011c06780b30a3e1bac36983930145004602380cf00223cac0584011806a0044002824b01a61abc2c58de500be098c66080fd005205440568511026600dc25c80c10186029417a8043194a03dc03a40438eee1dbc3b18c8f0736021408840378f5610aa01ac035001201140154035808600d40258037000a390402f4037808600d423880f5006e2e92025c043207a00d402280cf00be34940ac80b10dc6036a022ceb90069010e01a8eb9008600d40028c850e3232c402580451e7d012e02180050152321438c871100de0aa404e80d3198202b409781870a9e164401a8155124602fc3db87ed09aa012c05c8769124d012e0548027200a00b2022c4b909a210ac0584043806a00dc0238116806f00d428a8e4f1ede164424687d31ff606746cc403580d6164401a844d1ed900d6372806b091a298452f8591021a351a015cd7f00d50096010809a80473edc6548dfe803300647d29029003211d4011813f0211008e00c85871ac61234326831f062e0bbc7e0865514de113c2538edf004616ac83c8b230831008e02b80551a65006624780191ec6002200cca53207a00645378a01008638a40178a36803301bc32d832309d640f41548140802b123c2488015019615d40434015800612440028015001200640588d25009d00662308dd8802b118465d808b009d0046001848101aa1f7a007cdcd010e0a140158047019e37c40078dbb0386038c6b382cf053a0c044d68e6303d2259c0c4897a801f17e40fb806c801b02b404380cb02fe05a44b44009802216740078aad002203bc22884af0b0a002463c8019091e2844509815f1e4200dc00689f7196d0036008800902be114411e8025161e00d45908023163a284450990010216005406b80630d7e003201bcf210dee02f43708072801f004402280190012113400784ae803300442d1844d003100d600880e90011008e2c98010801f1fbc04c4009802200245338b168013002408e8b2080132c64007800900220254556803b091e2c445088a13194a1dbc3bc877b0e26012c22680e51b8a32ac2eb85db1efa122c58f8587211e33c46c8400f8012004400780090022123c58c8b1100462c7c2458c91164232943b7877b020d008e7bc8010801f2bcc5564009802200242cf810f16222c4c0078aad16323a64590400f828a0026008811b1642004422684271422284c0078b1f021219547d280090121003e0088593163a123c58791110fbe167404c800f1eca04b409c84db161a00dc58a4019802212bc78a807708ca006404b8093155a014c6948b1f004610ac58c876f0ef200ec389804b01ca00d200cc011095e166458e8f15091e3b7c590805d161e2c7c2ba89f100ee019404a8aad0552033458c87db00761fb44f98ef71fba0062032cb1f161e1194008800f027204b458a8efb1619017658780111e2a1194257848f1dbe2c842cc8b1d14221b9400486d3044e017455680950dfe1024006cb150272003202ec0111e2a119469486e51a8e037c2578a111426011407d809880a7004478a84af00a6048c58f4053802212bc04b84df1632122c01d80231c0900d600884a30ef611c458e8c2509be00d436c8b190f0a1dec2858011091615647808575155a29bc587403588c2189c58c85d71e2d008e25c8def00273d9404c400d88ea28445878a131626026425084a308e2119458a80530d5e0fc40068165004602ac0bd801320b2059c0bc8bd316320174690876307360bd401184a10946119469487bf19b6137c0f385d71cd203fc3e585af018a00d430984b908b211742208e3d0a7101761f887350f021eb40cb80e500ca00d47b98f290bde12e426f85d70a72115c220401382320172006c47516262c5435780531422026403b84a1094611cc237847108ca11840068735002634a437287bf00121b4c6a382492062264412189cd03ee3cba009cb150026017637281e080272c3c1f886af02ce065c0728f731e52007c25c856500ba1bfc58880eb1475003623a8b15161e2c4c0298a1114260264251846508c21d8c07c83531a521b940048d470da6089c06f895b048600340099000801f11d45878b1308ca003c58a80531f021dac3d6816702d21d8c58680f906a63faa007c47509462c3c2ba8371001e271442d8b19138e) (ReplayFast.packedGroup 5 0x340018005001e02c4005805f04ca00440128015010e000403585150922034c09a83f1007203c448e8941036214f414b856d005e070c06e4017801a000401540158dca0032007c00d000224ec035400d8006013c0068009000240ac035400d8006013c000806b001636b40584001803a006c0068009002a021c7638715191e04dc012800f01a20084372800103963dfc13b8b23060602b44a4835307420ea449f85111c12044c4a089470aae029c00b40018042003c0068009002a021c09b80c71d8e1c54647800100be007438e8d2b00ea08743df8299218e0af2010c00f001a002400a8087026e3b1c38a8c8f0002022200ec00d001200540438ec70e2a323c09b800f00060014132800100bd006e0068009002a021c7638715191e04dc0108025001e0dc400180b70002013c03487bf125609240764015802a0034004800f008e033c00580b1053e09c402d400d801e00340ab8de7001a00560088088801b003c00d84651df6003c00d846502ba0054058808706e2000c00280ad025a144400e80cb02fe15d40b4897500460aa4206828912ee25bc00686070c1214dc4bd87a90dde32c44bc897d151610a2011c0210142244200ec00f02420ffc83c401b805205740108a1b003a020a00ac00f004202ea007c02d0fde034c016803d001e049c00180050d5e01d400d8009002a008c043401b80363a54058402d803602c406980210006001402380cf018e017c131804f002200c405083f1005a01d410e80af1e560a5a016c01b203e02c200dc0030036021c008804f0036021c0078003000a34940a880088037034c00d803d0006001400781270d5e27fc06585750eea039a00dc0c7000600140c384270a4e017c0278d8d20f200b474c80750066003c293801b1ad20592019c491000601640a5400f8042000c00280d30d5e149c063803f010e04e401980b1001e017c050826307e224a448a891d0dea013c493802d1d3201d467a89190612267c0a68124801f00fc043800f0aea05aa007c0330162000c00280d3007e021c0058009007a04e435785270eea01d411b800e8067034c01f80870272000c00286af006600f402180090047008c0b54043806611ec11f403381a600fc04381390042000c002805f0142098c1f88915197a247414b81c312da267c4d38032807f000c0698011007e01d402780151bce002200ac0c70022032c2858003000a018454f80150e2a1dec65585d7005a122c7be403f8022000c3f7804e807b000c002826901cd00de1328048806b12bc03b84a6806300440438d6316f9009e0188027006e00d48888f7301fa026201bc0370972031c01e8a671e4e))) (q (q (ReplayFast.packedGroup 4 0x16747b285d109720014681801704b2001c046800c802f00042ce8f650972040422685d115e629bc00980090006299c00c84030b5e057c5bb8049172a007c06c810307be436a002c001001e2bcc5378013001211340018a67000a2e6c5be80371771003e00180130012000400a859d2222010403887190e361c446588733194e005c007809900f22dfc5e08a631bfe12e40ad90d6801f0004226859d001e004c00480710e36329c001801101fa37b45e08c25097213241758ed509d62e3c357807f1751005e0009111089a16740078027002600240059005085619c404c4015993e0002009c8010001003e000848f00690036132826b1711000e00185930001000e00680011b1e0024537802700222f2c08e8bcd089a299c5db8bbf0916000a006c001089a003400484751f5500360068ba1023a2f34037800114ce2edc226800f009a12e47bb859d0025003e006811d179a01bc0008a67176e16bc2da815f17250036000808f0012299c0058bb6800b0004246858d0069000e0058ba1190a099438a80c91c8e1dec10b85af023d0006006800100d6000c2c080048007000c200800c800b00540068491000201ac28a856d0ace037c0018161001e02c400b80090022002c02f8025010e02b40be812907d20f7c48b891d05662492001c0170012) (ReplayFast.packedGroup 2 0x2eec5c385ab0806298c12185af179e17a400f820b01b21ba41ef86fe801b001c000844d14ce072c04080171775001e000859d1eca132425c8101089a17445798a6f00260024001801904b200345c38ba5000e298c0288d93179d00362398cb2800f2e9412e8b96800b003c080800115e617e40098009089a)) (q (ReplayFast.packedGroup 1 0xec04c801101fa37b478c8dc70972137c7024003800a0004226859d01c2003400380010b3a3d9426d84b9020211342e88a6f002600240018a670032) (ReplayFast.packedGroup 0 0x13001200042268a67000a000c013801508e62eec8888bc30016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25842 : (runProg 6 (evenMask 217) (s25842,get4 s25842 0) p25842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h2 h7 h8 h36 h38 h55 h71 h74 h85 h99 h108 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25842 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),(R (R Z5958 u7 7) u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z7408,Z1640,Z1640⟩,Z2758⟩,⟨⟨(R Z297 u69 69),(R Z4304 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1131 85),Z6340,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u101 Z1941 101),(R Z2998 u124 124)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4688,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u74 Z1347 74),Z6840,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R (R u108 Z2272 108) u124 124),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R Z774 u71 71),Z5076,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1509,(R (R Z7074 u7 7) u71 71),Z1509,Z1509⟩,(R u108 Z2462 108),Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,Z6060,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7456 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R Z404 u71 71),Z4400,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u119 Z1181 119),(R Z6589 u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2050,(R u121 Z3137 121)⟩,⟨⟨(R Z668 u69 69),(R Z4759 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z6898 u7 7) u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2317 101),Z3432⟩,⟨⟨Z811,Z5132,Z811,Z811⟩,⟨Z1529,(R (R Z7112 u7 7) u71 71),Z1529,Z1529⟩,(R u128 (R u108 Z2480 108) 128),Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1034 116),(R (R Z6123 u7 7) u71 71),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1791,Z7540,Z1791,Z1791⟩,(R u57 Z2926 57)⟩,⟨⟨(R u74 Z507 74),Z4492,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1225 u8 8),(R (R Z6736 u7 7) u71 71),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R Z2141 u10 10) u44 44),Z3192⟩,⟨⟨Z699,(R Z4802 u8 8),Z699,Z699⟩,⟨(R u27 Z1403 27),Z6954,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2374,Z3509⟩,⟨⟨(R u65 Z859 65),Z5165,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,(R (R (R Z7140 u7 7) u71 71) u99 99),Z1549,Z1549⟩,(R u116 Z2571 116),Z3783⟩⟩,⟨⟨⟨Z189,(R Z4176 u120 120),Z189,Z189⟩,⟨Z1109,(R (R Z6148 u7 7) u71 71),Z1109,Z1109⟩,⟨(R u101 Z1889 101),(R Z7736 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z558 91),(R Z4584 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1253 u120 120),Z6774,(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2181,(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨(R u74 Z716 74),(R Z4887 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1476,Z7022,Z1476,Z1476⟩,Z2418,Z3602⟩,⟨⟨Z911,(R Z5439 u120 120),Z911,Z911⟩,⟨(R u91 Z1586 91),Z7340,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2676 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3884,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u91 Z967 91),Z5972,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1645 128),Z7429,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2768⟩,⟨⟨Z392,Z4324,Z392,Z392⟩,⟨Z1135,Z6456,Z1135,Z1135⟩,(R u37 Z1960 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 Z610 108),(R (R Z4712 u120 120) u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u74 Z1353 74),Z6857,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2276,Z3339⟩,⟨⟨Z783,(R Z5085 u124 124),Z783,Z783⟩,⟨Z1513,(R (R Z7083 u7 7) u71 71),Z1513,Z1513⟩,(R u128 (R u108 Z2467 108) 128),Z3670⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4020 u8 8),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1014 u52 52),Z6080,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7501,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4428,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1201,Z6656,Z1201,Z1201⟩,Z2059,(R Z3155 u117 117)⟩,⟨⟨Z673,(R Z4766 u8 8),Z673,Z673⟩,⟨(R u91 Z1389 91),Z6932,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2333,Z3441⟩,⟨⟨Z818,Z5137,Z818,Z818⟩,⟨Z1536,(R (R (R Z7119 u7 7) u71 71) u99 99),Z1536,Z1536⟩,(R u57 Z2499 57),Z3745⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4128,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u85 Z1070 85),(R (R Z6127 u7 7) u71 71),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1859 108),Z7646,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z511 74),(R Z4516 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1230,(R (R Z6740 u7 7) u71 71),Z1230,Z1230⟩,(R u108 (R u74 Z2147 74) 108),(R u128 Z3196 128)⟩,⟨⟨(R u74 Z704 74),(R Z4812 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1423 91),Z6979,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2379,Z3546⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5176,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),(R (R Z7149 u7 7) u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2580 116),Z3789⟩⟩,⟨⟨⟨Z193,Z4208,Z193,Z193⟩,⟨Z1113,(R (R Z6159 u7 7) u71 71),Z1113,Z1113⟩,⟨(R u101 Z1895 101),Z7745,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z582,(R Z4608 u120 120),Z582,Z582⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6782,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2203 108),(R u128 Z3247 128)⟩,⟨⟨Z728,Z5058,Z728,Z728⟩,⟨Z1483,(R (R Z7057 u7 7) u71 71),Z1483,Z1483⟩,Z2430,Z3616⟩,⟨⟨Z921,(R Z5504 u120 120),Z921,Z921⟩,⟨(R u91 Z1596 91),Z7356,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R (R u116 Z2694 116) u120 120) u124 124),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),(R (R Z6030 u7 7) u71 71),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,Z7438,Z1649,Z1649⟩,(R Z2777 u38 38)⟩,⟨⟨Z396,Z4344,Z396,Z396⟩,⟨Z1139,Z6494,Z1139,Z1139⟩,(R u119 (R u101 Z1998 101) 119),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z640,(R Z4751 u8 8),Z640,Z640⟩,⟨(R u27 Z1371 27),(R (R Z6887 u7 7) u71 71),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u37 Z2285 37),Z3353⟩,⟨⟨Z790,Z5100,Z790,Z790⟩,⟨Z1519,(R (R Z7087 u7 7) u71 71),Z1519,Z1519⟩,(R u128 Z2471 128),Z3692⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4033 u8 8) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1022 116),(R (R Z6110 u7 7) u71 71),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1760,Z7512,Z1760,Z1760⟩,(R (R (R Z2880 u52 52) u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4452,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1208,Z6717,Z1208,Z1208⟩,(R Z2063 u120 120),(R Z3179 u64 64)⟩,⟨⟨Z680,(R (R Z4780 u8 8) u120 120),Z680,Z680⟩,⟨(R u91 Z1393 91),(R Z6937 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2348,Z3470⟩,⟨⟨Z823,(R Z5150 u36 36),Z823,Z823⟩,⟨Z1540,(R (R Z7125 u7 7) u71 71),Z1540,Z1540⟩,Z2547,Z3750⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4144,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z6132 u7 7) u71 71),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u116 Z1863 116),(R Z7654 u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z541 91),Z4548,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,Z6764,Z1238,Z1238⟩,(R u108 Z2154 108),(R u128 Z3200 128)⟩,⟨⟨(R u74 Z708 74),(R Z4838 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1446 u124 124),Z6993,(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2388,Z3563⟩,⟨⟨Z898,Z5182,Z898,Z898⟩,⟨(R u27 Z1565 27),Z7293,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2586,Z3813⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z4256,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1123 85),Z6296,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1933 101),(R Z7773 u99 99),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z593 74),Z4644,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6790,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2254 108),(R u128 Z3294 128)⟩,⟨⟨Z753,Z5064,Z753,Z753⟩,⟨Z1500,(R (R Z7062 u7 7) u71 71),Z1500,Z1500⟩,Z2435,Z3633⟩,⟨⟨Z925,(R (R Z5770 u36 36) u120 120),Z925,Z925⟩,⟨Z1620,Z7372,Z1620,Z1620⟩,(R (R (R u116 Z2699 116) u120 120) u124 124),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3988 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z6044,Z992,Z992⟩,⟨Z1653,Z7448,Z1653,Z1653⟩,Z2797⟩,⟨⟨(R Z400 u71 71),(R Z4360 u124 124),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1148,Z6558,Z1148,Z1148⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R u57 Z3106 57)⟩,⟨⟨Z647,(R Z4755 u8 8),Z647,Z647⟩,⟨(R u91 Z1379 91),(R (R (R Z6892 u7 7) u71 71) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2310 101),Z3375⟩,⟨⟨(R Z801 u8 8),(R Z5112 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1525,(R (R Z7107 u7 7) u71 71),Z1525,Z1525⟩,(R u128 Z2475 128),Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R (R Z6115 u7 7) u71 71),Z1029,Z1029⟩,⟨(R Z1786 u36 36),Z7528,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u74 Z499 74),Z4472,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1216,Z6726,Z1216,Z1216⟩,Z2117,(R Z3184 u64 64)⟩,⟨⟨Z687,(R Z4785 u8 8),Z687,Z687⟩,⟨(R u27 Z1399 27),Z6948,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2354 u38 38),Z3489⟩,⟨⟨Z829,Z5159,Z829,Z829⟩,⟨Z1544,(R (R Z7132 u7 7) u71 71),Z1544,Z1544⟩,(R Z2563 u52 52),Z3762⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,⟨Z1095,(R (R Z6138 u7 7) u71 71),Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z7691,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z550 91),(R Z4568 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1249 u120 120),Z6769,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 (R u74 Z2158 74) 108),Z3211⟩,⟨⟨Z712,(R (R Z4866 u8 8) u36 36),Z712,Z712⟩,⟨(R Z1469 u21 21),(R Z7001 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2403,Z3579⟩,⟨⟨(R Z907 u2 2),(R Z5191 u124 124),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u27 Z1572 27),Z7301,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2616 u52 52) u55 55),Z3823⟩⟩,⟨⟨⟨Z287,Z4288,Z287,Z287⟩,⟨(R u85 Z1127 85),(R Z6314 u99 99),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u101 Z1937 101),(R u121 Z2979 121)⟩,⟨⟨(R u74 Z602 74),Z4668,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1330 u10 10),Z6800,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u108 Z2262 108),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z763,(R Z5070 u124 124),Z763,Z763⟩,⟨Z1504,(R (R Z7070 u7 7) u71 71),Z1504,Z1504⟩,Z2450,Z3641⟩,⟨⟨Z932,(R (R Z5847 u120 120) u124 124),Z932,Z932⟩,⟨(R Z1631 u64 64),Z7401,(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2753,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R (R Z5960 u7 7) u71 71),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1641 128),Z7424,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2762⟩,⟨⟨(R Z298 u69 69),Z4308,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1132,Z6362,Z1132,Z1132⟩,Z1957,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4696 u120 120),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u74 Z1350 74),Z6842,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R (R u108 Z2273 108) u124 124),Z3322⟩,⟨⟨(R Z775 u71 71),Z5079,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1510,(R (R Z7076 u7 7) u71 71),Z1510,Z1510⟩,(R u128 Z2464 128),Z3651⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4008 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1011 u52 52),(R Z6066 u99 99),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7458 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z405,(R Z4408 u120 120),Z405,Z405⟩,⟨(R u119 Z1183 119),(R Z6592 u99 99),(R u119 Z1183 119),(R u119 Z1183 119)⟩,Z2052,(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),(R Z4761 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1385 91),Z6917,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2320 101),Z3433⟩,⟨⟨Z814,(R Z5134 u120 120),Z814,Z814⟩,⟨Z1530,(R (R Z7113 u7 7) u71 71),Z1530,Z1530⟩,(R u128 Z2481 128),Z3724⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z4100,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u116 Z1035 116),(R (R Z6124 u7 7) u71 71),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1855 108),Z7640,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u74 Z508 74),Z4496,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1227 u8 8),(R (R Z6737 u7 7) u71 71),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R (R Z2143 u10 10) u44 44),Z3193⟩,⟨⟨Z700,(R (R Z4803 u8 8) u36 36),Z700,Z700⟩,⟨(R u27 Z1404 27),Z6956,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2376,Z3510⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5171,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1550,(R (R (R Z7142 u7 7) u71 71) u99 99),Z1550,Z1550⟩,Z2577,Z3784⟩⟩,⟨⟨⟨Z190,(R Z4180 u124 124),Z190,Z190⟩,⟨Z1110,(R (R Z6150 u7 7) u71 71),Z1110,Z1110⟩,⟨(R u101 Z1890 101),(R Z7738 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z560,(R Z4588 u36 36),Z560,Z560⟩,⟨Z1254,Z6776,Z1254,Z1254⟩,Z2188,(R u128 Z3240 128)⟩,⟨⟨Z717,(R (R (R Z4898 u8 8) u120 120) u124 124),Z717,Z717⟩,⟨Z1477,(R (R Z7053 u7 7) u71 71),Z1477,Z1477⟩,Z2424,Z3603⟩,⟨⟨Z913,(R Z5490 u120 120),Z913,Z913⟩,⟨(R u91 Z1590 91),Z7343,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2677 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R Z5994 u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,Z7431,Z1646,Z1646⟩,Z2771⟩,⟨⟨Z393,Z4328,Z393,Z393⟩,⟨Z1136,(R Z6458 u99 99),Z1136,Z1136⟩,(R u37 Z1969 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 Z611 108),(R Z4716 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1355,Z6871,Z1355,Z1355⟩,(R u37 Z2278 37),Z3341⟩,⟨⟨Z784,Z5087,Z784,Z784⟩,⟨Z1515,(R (R Z7084 u7 7) u71 71),Z1515,Z1515⟩,(R u108 Z2468 108),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z6082,Z1016,Z1016⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z7502,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,(R (R u119 (R Z2855 u117 117) 119) u120 120)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4432 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1202,Z6663,Z1202,Z1202⟩,(R Z2060 u120 120),Z3158⟩,⟨⟨Z674,(R Z4767 u8 8),Z674,Z674⟩,⟨(R u91 Z1390 91),Z6934,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2341,Z3443⟩,⟨⟨Z819,(R Z5138 u36 36),Z819,Z819⟩,⟨Z1537,(R (R Z7120 u7 7) u71 71),Z1537,Z1537⟩,(R u121 Z2516 121),Z3746⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4132,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u85 Z1073 85),(R (R Z6128 u7 7) u71 71),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 Z1860 116),Z7647,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z518 27),Z4532,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,(R (R Z6742 u7 7) u71 71),Z1232,Z1232⟩,Z2148,(R u128 Z3197 128)⟩,⟨⟨Z705,(R Z4815 u8 8),Z705,Z705⟩,⟨(R u91 Z1425 91),Z6982,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2380,Z3547⟩,⟨⟨Z883,Z5177,Z883,Z883⟩,⟨(R u27 Z1558 27),(R (R Z7158 u7 7) u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2581 116),Z3803⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4216 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,(R (R Z6160 u7 7) u71 71),Z1114,Z1114⟩,⟨(R u101 Z1898 101),Z7756,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4616,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6783,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2222 u99 99),(R u119 Z3251 119)⟩,⟨⟨Z737,Z5059,Z737,Z737⟩,⟨(R u85 Z1487 85),(R (R Z7058 u7 7) u71 71),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2431,Z3619⟩,⟨⟨Z922,(R Z5634 u120 120),Z922,Z922⟩,⟨(R u91 Z1597 91),Z7359,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),(R (R Z6032 u7 7) u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1650 128),(R Z7444 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R Z2778 u38 38)⟩,⟨⟨Z397,Z4348,Z397,Z397⟩,⟨Z1140,Z6510,Z1140,Z1140⟩,Z2011,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z642,(R Z4752 u8 8),Z642,Z642⟩,⟨(R u27 Z1372 27),(R (R Z6889 u7 7) u71 71),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u37 Z2291 37),Z3359⟩,⟨⟨Z793,Z5106,Z793,Z793⟩,⟨Z1520,(R (R Z7089 u7 7) u71 71),Z1520,Z1520⟩,(R u108 Z2472 108),Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4036 u8 8) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1025 116),(R (R Z6112 u7 7) u71 71),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1761,Z7519,Z1761,Z1761⟩,(R (R (R Z2881 u52 52) u55 55) u64 64)⟩,⟨⟨(R u74 Z488 74),(R Z4456 u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1210,Z6719,Z1210,Z1210⟩,(R u57 Z2067 57),(R Z3180 u64 64)⟩,⟨⟨Z681,(R (R Z4781 u8 8) u124 124),Z681,Z681⟩,⟨(R u27 Z1395 27),Z6940,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2350 u38 38),Z3472⟩,⟨⟨Z825,(R (R Z5153 u36 36) u120 120),Z825,Z825⟩,⟨Z1541,(R (R (R Z7128 u7 7) u71 71) u99 99),Z1541,Z1541⟩,Z2558,Z3752⟩⟩,⟨⟨⟨Z172,Z4148,Z172,Z172⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R (R Z6134 u7 7) u71 71) u99 99),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7655 u99 99),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z544 91),(R Z4556 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1239,Z6765,Z1239,Z1239⟩,(R u108 Z2155 108),Z3202⟩,⟨⟨(R u74 Z709 74),(R Z4853 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1447,Z6995,Z1447,Z1447⟩,Z2389,Z3564⟩,⟨⟨Z901,(R (R Z5187 u120 120) u124 124),Z901,Z901⟩,⟨(R u27 Z1566 27),Z7296,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2587,Z3814⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4264,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1124 85),Z6304,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1934 101),(R Z7788 u99 99),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4652,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6795,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2256 108),(R u128 Z3300 128)⟩,⟨⟨Z754,Z5065,Z754,Z754⟩,⟨Z1501,(R (R Z7063 u7 7) u71 71),Z1501,Z1501⟩,Z2437,Z3635⟩,⟨⟨Z927,(R (R Z5771 u36 36) u124 124),Z927,Z927⟩,⟨(R Z1628 u64 64),Z7385,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u37 Z2706 37),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3992 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z6046,Z995,Z995⟩,⟨Z1659,Z7450,Z1659,Z1659⟩,Z2799⟩,⟨⟨(R Z401 u71 71),Z4364,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u85 Z1175 85),Z6560,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R Z2035 u8 8) u38 38),(R u57 Z3112 57)⟩,⟨⟨Z660,(R Z4756 u8 8),Z660,Z660⟩,⟨(R u91 Z1381 91),(R (R Z6893 u7 7) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2311 101),Z3376⟩,⟨⟨(R Z803 u8 8),Z5114,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1526,(R (R Z7108 u7 7) u71 71),Z1526,Z1526⟩,(R u128 Z2477 128),Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1030 116),(R (R Z6116 u7 7) u71 71),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1787 u36 36),(R Z7531 u99 99),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u74 Z501 74),(R Z4476 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1219,(R (R Z6732 u7 7) u71 71),Z1219,Z1219⟩,Z2122,(R u128 Z3186 128)⟩,⟨⟨Z691,(R Z4788 u8 8),Z691,Z691⟩,⟨(R u27 Z1400 27),Z6949,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2355 u38 38),Z3491⟩,⟨⟨Z830,(R Z5161 u120 120),Z830,Z830⟩,⟨Z1545,(R (R Z7134 u7 7) u71 71),Z1545,Z1545⟩,(R Z2565 u52 52),Z3763⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,⟨Z1106,(R (R Z6139 u7 7) u71 71),Z1106,Z1106⟩,⟨(R u37 Z1881 37),Z7694,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z554 91),(R Z4572 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1250 u120 120),(R Z6770 u99 99),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 (R u74 Z2159 74) 108),(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z713,(R Z4869 u8 8),Z713,Z713⟩,⟨Z1470,(R Z7006 u99 99),Z1470,Z1470⟩,Z2404,Z3589⟩,⟨⟨(R Z908 u2 2),Z5192,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u91 Z1580 91),Z7304,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u119 (R u116 Z2621 116) 119),Z3828⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4292,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1128 85),Z6318,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u101 Z1938 101),(R u121 Z2980 121)⟩,⟨⟨(R u74 Z603 74),Z4676,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1331 u10 10),Z6819,(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u108 Z2264 108),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z766,Z5071,Z766,Z766⟩,⟨Z1505,(R (R Z7071 u7 7) u71 71),Z1505,Z1505⟩,(R (R Z2456 u44 44) u64 64),Z3642⟩,⟨⟨Z933,(R Z5848 u120 120),Z933,Z933⟩,⟨(R Z1632 u64 64),(R Z7402 u99 99),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2754,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z5966,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1642 128),Z7426,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2764⟩,⟨⟨Z390,Z4316,Z390,Z390⟩,⟨Z1133,Z6364,Z1133,Z1133⟩,Z1958,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z608,(R Z4700 u124 124),Z608,Z608⟩,⟨Z1351,Z6843,Z1351,Z1351⟩,(R (R u108 Z2274 108) u124 124),Z3327⟩,⟨⟨(R Z776 u71 71),Z5081,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1511,(R (R Z7077 u7 7) u71 71),Z1511,Z1511⟩,Z2465,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4012 u8 8) u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1012 u52 52),Z6070,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7462,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u119 Z2850 119)⟩,⟨⟨Z406,Z4416,Z406,Z406⟩,⟨(R u119 (R u85 Z1187 85) 119),Z6606,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,Z2055,(R u121 Z3144 121)⟩,⟨⟨(R Z670 u69 69),(R (R Z4764 u8 8) u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),Z6921,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2322 101),Z3437⟩,⟨⟨Z815,(R Z5135 u124 124),Z815,Z815⟩,⟨Z1531,(R (R Z7115 u7 7) u71 71),Z1531,Z1531⟩,(R u57 Z2490 57),Z3742⟩⟩,⟨⟨⟨Z141,(R Z4108 u120 120),Z141,Z141⟩,⟨Z1036,(R (R Z6125 u7 7) u71 71),Z1036,Z1036⟩,⟨(R u116 Z1856 116),(R Z7643 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z509 74),(R Z4500 u120 120),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1228,(R (R Z6738 u7 7) u71 71),Z1228,Z1228⟩,(R u108 Z2144 108),Z3194⟩,⟨⟨(R u74 Z702 74),(R (R Z4809 u8 8) u120 120),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1421 91),Z6972,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2377,Z3512⟩,⟨⟨(R u65 Z866 65),(R Z5174 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,(R (R Z7146 u7 7) u71 71),Z1552,Z1552⟩,(R u116 Z2578 116),Z3786⟩⟩,⟨⟨⟨Z191,Z4184,Z191,Z191⟩,⟨Z1111,(R (R Z6157 u7 7) u71 71),Z1111,Z1111⟩,⟨(R u101 Z1891 101),Z7742,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6779,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2193 u44 44),(R u128 (R u119 Z3245 119) 128)⟩,⟨⟨Z721,(R (R Z4899 u8 8) u120 120),Z721,Z721⟩,⟨(R u85 Z1481 85),(R (R Z7054 u7 7) u71 71),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2427,Z3604⟩,⟨⟨Z914,Z5492,Z914,Z914⟩,⟨(R u91 Z1591 91),Z7347,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2683 116),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z5998,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1647 128),Z7434,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R Z2774 u38 38)⟩,⟨⟨Z394,(R Z4332 u36 36),Z394,Z394⟩,⟨Z1137,(R Z6460 u99 99),Z1137,Z1137⟩,(R u101 Z1986 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z618,(R Z4720 u120 120),Z618,Z618⟩,⟨(R u27 Z1363 27),(R (R Z6885 u7 7) u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u37 Z2281 37),Z3351⟩,⟨⟨Z787,Z5095,Z787,Z787⟩,⟨Z1516,(R (R Z7085 u7 7) u71 71),Z1516,Z1516⟩,(R u128 Z2469 128),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4028 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R (R Z6106 u7 7) u71 71),Z1018,Z1018⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z7506,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,(R (R u119 (R Z2856 u117 117) 119) u120 120)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4444,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1205,(R (R Z6713 u7 7) u71 71),Z1205,Z1205⟩,(R Z2061 u120 120),Z3168⟩,⟨⟨Z675,(R Z4771 u8 8),Z675,Z675⟩,⟨(R u91 Z1391 91),Z6935,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2342,Z3456⟩,⟨⟨Z820,Z5146,Z820,Z820⟩,⟨Z1538,(R (R Z7122 u7 7) u71 71),Z1538,Z1538⟩,(R Z2537 u117 117),Z3747⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4136,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u85 Z1079 85),(R (R Z6129 u7 7) u71 71),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7649,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z522 27),Z4536,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1233,(R (R Z6743 u7 7) u71 71),Z1233,Z1233⟩,(R u74 Z2150 74),(R u128 Z3198 128)⟩,⟨⟨Z706,(R (R Z4822 u8 8) u120 120),Z706,Z706⟩,⟨(R u91 Z1426 91),Z6986,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2381,Z3550⟩,⟨⟨Z894,(R Z5180 u124 124),Z894,Z894⟩,⟨(R u27 Z1559 27),(R (R Z7160 u7 7) u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2582 116),Z3810⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4232,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,Z6250,Z1115,Z1115⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z7760,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4632,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6787,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2251 108),(R u119 Z3257 119)⟩,⟨⟨Z747,Z5061,Z747,Z747⟩,⟨(R u85 Z1493 85),(R (R (R Z7059 u7 7) u71 71) u99 99),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2432,Z3620⟩,⟨⟨Z923,(R Z5754 u36 36),Z923,Z923⟩,⟨(R u91 Z1598 91),(R Z7365 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R u116 Z2696 116) u120 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3980 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z6038,Z985,Z985⟩,⟨(R u128 Z1651 128),Z7445,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R Z2779 u38 38)⟩,⟨⟨Z398,Z4352,Z398,Z398⟩,⟨Z1141,Z6512,Z1141,Z1141⟩,Z2019,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z643,(R Z4753 u8 8),Z643,Z643⟩,⟨(R u27 Z1377 27),(R (R Z6890 u7 7) u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2304 101),Z3372⟩,⟨⟨Z796,Z5107,Z796,Z796⟩,⟨Z1522,(R (R Z7090 u7 7) u71 71),Z1522,Z1522⟩,(R u128 (R u108 Z2473 108) 128),Z3696⟩⟩,⟨⟨⟨Z88,(R (R Z4040 u8 8) u124 124),Z88,Z88⟩,⟨Z1026,(R (R Z6113 u7 7) u71 71),Z1026,Z1026⟩,⟨Z1762,(R Z7522 u99 99),Z1762,Z1762⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨(R u74 Z497 74),(R Z4460 u124 124),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1212,Z6721,Z1212,Z1212⟩,(R u121 Z2093 121),(R Z3181 u64 64)⟩,⟨⟨Z685,(R Z4782 u8 8),Z685,Z685⟩,⟨(R u27 Z1397 27),Z6941,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2351 u38 38),Z3473⟩,⟨⟨Z826,(R Z5155 u36 36),Z826,Z826⟩,⟨Z1542,(R (R Z7129 u7 7) u71 71),Z1542,Z1542⟩,Z2560,Z3756⟩⟩,⟨⟨⟨Z173,(R Z4152 u36 36),Z173,Z173⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R (R Z6136 u7 7) u71 71) u99 99),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1878 37),(R Z7657 u99 99),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z546 91),(R Z4560 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1241,Z6767,Z1241,Z1241⟩,(R u108 (R u74 Z2156 74) 108),Z3204⟩,⟨⟨(R u74 Z710 74),(R (R Z4855 u8 8) u120 120),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1450,Z6996,Z1450,Z1450⟩,Z2392,Z3569⟩,⟨⟨(R Z904 u2 2),(R Z5189 u120 120),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u27 Z1570 27),Z7297,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2592,Z3816⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4276 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),Z6308,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1935 101),Z7809,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z596,(R Z4660 u120 120),Z596,Z596⟩,⟨Z1307,Z6796,Z1307,Z1307⟩,(R u108 Z2258 108),(R u128 Z3306 128)⟩,⟨⟨Z757,Z5066,Z757,Z757⟩,⟨Z1502,(R (R Z7065 u7 7) u71 71),Z1502,Z1502⟩,Z2439,Z3637⟩,⟨⟨Z930,(R Z5772 u36 36),Z930,Z930⟩,⟨(R Z1629 u64 64),Z7399,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u37 Z2708 37),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3996 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z6048,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7453 u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R Z402 u71 71),Z4380,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R u85 Z1176 85),(R Z6570 u99 99),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u57 Z3118 57)⟩,⟨⟨(R Z665 u69 69),(R Z4757 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),(R (R Z6895 u7 7) u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2313 101),Z3378⟩,⟨⟨Z805,Z5120,Z805,Z805⟩,⟨Z1527,(R (R (R Z7109 u7 7) u71 71) u99 99),Z1527,Z1527⟩,(R u128 (R u108 Z2478 108) 128),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1031 116),(R (R Z6121 u7 7) u71 71),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1788 u36 36),(R Z7533 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z504 74),Z4484,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1222 u8 8),(R (R Z6733 u7 7) u71 71),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2134,(R u128 Z3187 128)⟩,⟨⟨(R Z694 u10 10),(R (R Z4795 u8 8) u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1401 27),Z6951,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2370,Z3495⟩,⟨⟨(R u1 Z833 1),(R Z5162 u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1546,(R (R (R Z7137 u7 7) u71 71) u99 99),Z1546,Z1546⟩,(R u116 Z2568 116),Z3776⟩⟩,⟨⟨⟨Z186,Z4164,Z186,Z186⟩,⟨Z1107,(R (R Z6140 u7 7) u71 71),Z1107,Z1107⟩,⟨(R u37 Z1885 37),(R Z7733 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4576 u36 36) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1251 u120 120),Z6771,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u74 Z2161 74),(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R u74 Z714 74),(R Z4874 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1473 u21 21),Z7010,(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2406,Z3595⟩,⟨⟨(R Z909 u2 2),Z5215,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u91 Z1584 91),Z7333,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2624 116),Z3829⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4296,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1129 85),Z6328,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u101 Z1939 101),(R u121 Z2981 121)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4680 u120 120),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1344,Z6823,Z1344,Z1344⟩,(R u108 Z2267 108),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R Z771 u71 71),Z5072,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1506,(R (R Z7072 u7 7) u71 71),Z1506,Z1506⟩,(R Z2459 u64 64),Z3644⟩,⟨⟨Z934,(R Z5919 u99 99),Z934,Z934⟩,⟨Z1634,Z7405,Z1634,Z1634⟩,Z2755,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z5968,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,Z7428,Z1644,Z1644⟩,Z2766⟩,⟨⟨Z391,Z4320,Z391,Z391⟩,⟨Z1134,(R Z6366 u99 99),Z1134,Z1134⟩,(R u37 Z1959 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z609 108),Z4704,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u74 Z1352 74),Z6845,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R (R u108 Z2275 108) u124 124),Z3337⟩,⟨⟨Z777,(R Z5084 u120 120),Z777,Z777⟩,⟨Z1512,(R (R Z7079 u7 7) u71 71),Z1512,Z1512⟩,(R u108 Z2466 108),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1013 u52 52),Z6078,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1712,Z7476,Z1712,Z1712⟩,(R (R u119 (R Z2853 u117 117) 119) u120 120)⟩,⟨⟨(R u1 Z417 1),Z4424,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6618,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R Z2058 u120 120),(R u121 Z3150 121)⟩,⟨⟨Z671,(R (R Z4765 u8 8) u124 124),Z671,Z671⟩,⟨(R u91 Z1388 91),Z6926,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2329,Z3439⟩,⟨⟨Z817,Z5136,Z817,Z817⟩,⟨Z1533,(R (R Z7118 u7 7) u71 71),Z1533,Z1533⟩,(R u57 Z2493 57),Z3743⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,⟨(R u85 Z1069 85),(R (R Z6126 u7 7) u71 71),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7644,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z510 74),Z4512,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1229,(R (R (R Z6739 u7 7) u71 71) u99 99),Z1229,Z1229⟩,(R u108 Z2145 108),(R u128 Z3195 128)⟩,⟨⟨(R u74 Z703 74),(R Z4811 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1422 91),Z6976,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2378,Z3514⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5175 u124 124),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1553,(R (R Z7147 u7 7) u71 71),Z1553,Z1553⟩,(R u116 Z2579 116),Z3787⟩⟩,⟨⟨⟨Z192,Z4196,Z192,Z192⟩,⟨Z1112,(R (R Z6158 u7 7) u71 71),Z1112,Z1112⟩,⟨(R u101 Z1894 101),Z7743,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z570,Z4604,Z570,Z570⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6781,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2197 108),(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨Z724,Z4919,Z724,Z724⟩,⟨(R u85 Z1482 85),(R (R Z7056 u7 7) u71 71),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2429,Z3613⟩,⟨⟨Z920,(R (R Z5503 u120 120) u124 124),Z920,Z920⟩,⟨(R u91 Z1592 91),(R Z7353 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2689 116),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3934 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z6000,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1648 128),(R Z7435 u99 99),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R Z2776 u38 38)⟩,⟨⟨Z395,Z4336,Z395,Z395⟩,⟨Z1138,Z6470,Z1138,Z1138⟩,(R u119 (R u101 Z1987 101) 119),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z621,(R Z4724 u124 124),Z621,Z621⟩,⟨(R u27 Z1364 27),(R (R Z6886 u7 7) u71 71),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u37 Z2284 37),Z3352⟩,⟨⟨Z789,(R Z5098 u120 120),Z789,Z789⟩,⟨Z1518,(R (R (R Z7086 u7 7) u71 71) u99 99),Z1518,Z1518⟩,Z2470,Z3691⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4032 u8 8),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1019 116),(R (R Z6108 u7 7) u71 71),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1759,Z7509,Z1759,Z1759⟩,Z2875⟩,⟨⟨(R u65 Z443 65),Z4448,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,Z6716,Z1206,Z1206⟩,(R Z2062 u120 120),Z3178⟩,⟨⟨Z679,(R Z4775 u8 8),Z679,Z679⟩,⟨(R u91 Z1392 91),Z6936,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2345,Z3465⟩,⟨⟨Z822,(R Z5148 u36 36),Z822,Z822⟩,⟨Z1539,(R (R Z7123 u7 7) u71 71),Z1539,Z1539⟩,Z2541,Z3749⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4140,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6130 u7 7) u71 71),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z1862 108),(R Z7652 u99 99),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z531 27),(R Z4540 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1235,(R (R Z6745 u7 7) u71 71),Z1235,Z1235⟩,(R u74 Z2152 74),(R u128 Z3199 128)⟩,⟨⟨Z707,(R Z4827 u8 8),Z707,Z707⟩,⟨(R u91 Z1428 91),(R Z6992 u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2382,Z3551⟩,⟨⟨Z896,Z5181,Z896,Z896⟩,⟨(R u27 Z1560 27),(R (R Z7164 u7 7) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2583 116),Z3811⟩⟩,⟨⟨⟨Z247,(R Z4240 u120 120),Z247,Z247⟩,⟨(R u85 Z1122 85),(R Z6258 u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1932 101),(R Z7770 u99 99),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z592 74),(R Z4636 u120 120),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6788,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2253 108),(R u128 Z3293 128)⟩,⟨⟨Z751,Z5062,Z751,Z751⟩,⟨Z1496,(R (R Z7060 u7 7) u71 71),Z1496,Z1496⟩,Z2433,Z3632⟩,⟨⟨Z924,(R Z5759 u36 36),Z924,Z924⟩,⟨Z1606,Z7371,Z1606,Z1606⟩,(R (R (R u116 Z2698 116) u120 120) u124 124),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3984 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z6040,Z989,Z989⟩,⟨(R u128 Z1652 128),Z7447,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2796⟩,⟨⟨Z399,(R Z4356 u120 120),Z399,Z399⟩,⟨Z1147,Z6538,Z1147,Z1147⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3105⟩,⟨⟨Z644,(R Z4754 u8 8),Z644,Z644⟩,⟨(R u91 Z1378 91),(R (R Z6891 u7 7) u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2307 101),Z3373⟩,⟨⟨(R Z798 u8 8),Z5109,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1524,(R (R Z7092 u7 7) u71 71),Z1524,Z1524⟩,(R u108 Z2474 108),Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4044 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1028 116),(R (R Z6114 u7 7) u71 71),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1763,Z7523,Z1763,Z1763⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u74 Z498 74),Z4464,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1214,Z6725,Z1214,Z1214⟩,Z2112,(R Z3182 u64 64)⟩,⟨⟨Z686,(R Z4784 u8 8),Z686,Z686⟩,⟨(R u27 Z1398 27),Z6943,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2353 u38 38),Z3475⟩,⟨⟨Z828,Z5158,Z828,Z828⟩,⟨Z1543,(R (R Z7131 u7 7) u71 71),Z1543,Z1543⟩,(R Z2562 u52 52),Z3760⟩⟩,⟨⟨⟨Z179,Z4156,Z179,Z179⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z6137 u7 7) u71 71),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1879 37),Z7664,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z548 91),(R Z4564 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1244,Z6768,Z1244,Z1244⟩,(R u108 Z2157 108),Z3209⟩,⟨⟨Z711,(R Z4857 u8 8),Z711,Z711⟩,⟨Z1457,Z6998,Z1457,Z1457⟩,Z2401,Z3572⟩,⟨⟨(R Z906 u2 2),(R Z5190 u124 124),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u27 Z1571 27),Z7299,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2594,Z3817⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4280,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u85 Z1126 85),Z6312,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1936 101),Z7834,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 Z600 108),Z4665,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1329,Z6798,Z1329,Z1329⟩,(R u108 Z2260 108),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z760,(R Z5069 u120 120),Z760,Z760⟩,⟨Z1503,(R (R Z7068 u7 7) u71 71),Z1503,Z1503⟩,Z2444,Z3639⟩,⟨⟨Z931,(R (R Z5784 u36 36) u120 120),Z931,Z931⟩,⟨(R Z1630 u64 64),Z7400,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R Z2722 u21 21) u55 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4000 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z6054,Z1003,Z1003⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7455 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R Z403 u71 71),(R Z4384 u36 36),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z6578 u99 99),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2046,(R u121 Z3132 121)⟩,⟨⟨(R Z666 u69 69),(R (R Z4758 u8 8) u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z6896 u7 7) u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2316 101),Z3380⟩,⟨⟨Z806,Z5131,Z806,Z806⟩,⟨Z1528,(R (R Z7110 u7 7) u71 71),Z1528,Z1528⟩,(R u108 Z2479 108),Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1033 116),(R (R Z6122 u7 7) u71 71),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1789 u36 36),(R Z7536 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u74 Z506 74),Z4488,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1224 u8 8),(R (R Z6734 u7 7) u71 71),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2140 u10 10) u44 44),(R u128 Z3188 128)⟩,⟨⟨(R u74 Z698 74),(R Z4800 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1402 27),Z6953,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2371,Z3508⟩,⟨⟨(R u1 Z840 1),Z5164,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1547,(R (R (R Z7139 u7 7) u71 71) u99 99),Z1547,Z1547⟩,(R u116 Z2570 116),Z3780⟩⟩,⟨⟨⟨Z188,Z4168,Z188,Z188⟩,⟨Z1108,(R (R Z6146 u7 7) u71 71),Z1108,Z1108⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7735 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2946⟩,⟨⟨(R u91 Z557 91),(R (R Z4580 u36 36) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1252 u120 120),Z6773,(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2170,(R Z3237 u55 55)⟩,⟨⟨(R u74 Z715 74),(R (R Z4885 u8 8) u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1475 85),Z7013,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2414,Z3596⟩,⟨⟨Z910,(R Z5218 u120 120),Z910,Z910⟩,⟨(R u91 Z1585 91),Z7337,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u119 (R u116 Z2627 116) 119),Z3830⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4300 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1130 85),Z6332,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u101 Z1940 101),(R u121 Z2982 121)⟩,⟨⟨(R u74 Z605 74),(R Z4684 u124 124),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1345 74),Z6826,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R (R u108 Z2270 108) u124 124),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R Z772 u71 71),Z5074,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1507,(R (R (R Z7073 u7 7) u71 71) u99 99),Z1507,Z1507⟩,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨⟨Z935,Z5954,Z935,Z935⟩,⟨(R u128 Z1636 128),Z7406,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2757,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25842 ok25842)
