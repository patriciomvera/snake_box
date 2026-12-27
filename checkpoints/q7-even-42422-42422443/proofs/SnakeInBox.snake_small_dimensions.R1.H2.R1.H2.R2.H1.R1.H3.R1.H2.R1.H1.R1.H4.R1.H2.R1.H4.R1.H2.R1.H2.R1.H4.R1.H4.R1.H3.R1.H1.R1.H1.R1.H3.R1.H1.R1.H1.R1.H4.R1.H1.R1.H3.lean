import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008898681950724136) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 7305577260705321746440) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 8781713125362212110384) (lf 5839167571) (lf 5839167571)) (lf 2023651)) (node (node (lf 122891) (lf 9150359763266782461976) (lf 122891) (lf 122891)) (node (lf 1369121227842879528) (lf 666609716033650700) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9298167940976811344076) (lf 14020102025499227619420)) (node (node (lf 7822230220957885309060) (lf 1117024661869101120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532059) (lf 8191048001141289992206) (lf 1532059) (lf 1532059)) (lf 15638241507) (lf 3227913)) (node (node (lf 52228882915343) (lf 1112510064575086618) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561924391044) (lf 130851816718356) (lf 116561924391044) (lf 116561924391044)) (lf 2056427) (lf 3260753))) (node (node (node (lf 1204359) (lf 1134992877669023772) (lf 1204359) (lf 1204359)) (node (lf 12550791331) (lf 8707556831907562078216) (lf 12550791331) (lf 12550791331)) (node (lf 121510330785941) (lf 9445732873716808532038) (lf 121510330785941) (lf 121510330785941)) (lf 16712114405)) (node (node (lf 9961593097067773902854) (lf 8264852999531353325596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 434227) (lf 96766418878476) (lf 434227) (lf 434227)) (lf 105784551419033653416149022) (lf 9445872513900345131228)) (node (node (lf 84122774184073) (lf 792708309194244104) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980123821) (lf 8707754993589701623822) (lf 16980123821) (lf 16980123821)) (lf 131407277777063) (lf 3227925)) (node (node (lf 6509813789) (lf 1112511167039520838) (lf 6509813789) (lf 6509813789)) (node (lf 1035945575865442438) (lf 8560181047596826542106) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9298240007367613317292) (lf 3318163))) (node (node (node (lf 1105927) (lf 1008901983707070510) (lf 1105927) (lf 1105927)) (node (lf 1941677) (lf 120955406614536) (lf 1941677) (lf 1941677)) (node (lf 1794139) (lf 122060555403356) (lf 1794139) (lf 1794139)) (lf 66528306077753)) (node (node (lf 79724123619464) (lf 6641602578033813061672) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515699) (lf 1062926485121794060) (lf 1515699) (lf 1515699)) (lf 1843297) (lf 9445881521099733975230)) (node (node (lf 981886983952629915) (lf 891789696731340812) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228243487) (lf 9445732842930482954254) (lf 4228243487) (lf 4228243487)) (lf 132506789404901) (lf 3359023)) (node (node (lf 1859747) (lf 15570722920) (lf 1859747) (lf 1859747)) (node (lf 1925327) (lf 8781641055673546145818) (lf 1925327) (lf 1925327)) (lf 140203773452463) (lf 3162479))) (node (node (node (lf 7305658333200028598407) (lf 5829873772398985314328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879702671) (lf 8781695088973470040072) (lf 11879702671) (lf 11879702671)) (node (lf 14698569883) (lf 8707863122861712195676) (lf 14698569883) (lf 14698569883)) (lf 8255266875)) (node (node (lf 46731190542357) (lf 9150593959243499175976) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 9445732841830971326476) (lf 4362543129) (lf 4362543129)) (lf 17181712604) (lf 141303956250849)) (node (node (lf 121506572230805) (lf 1112518859862933518) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575601) (lf 8707655917696434176020) (lf 12953575601) (lf 12953575601)) (lf 9150666052578913616040) (lf 3522871)) (node (node (lf 11745435815) (lf 76974940848136) (lf 11745435815) (lf 11745435815)) (node (lf 5302181903) (lf 990888681219424304) (lf 5302181903) (lf 5302181903)) (lf 141303419314353) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 702645114417414168) (lf 548869) (lf 548869)) (node (lf 128105521225897) (lf 8191020976244990836744) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430150867) (lf 1071965570347958342) (lf 14430150867) (lf 14430150867)) (lf 2056403)) (node (node (lf 1206988890263601156) (lf 9150395792063801491480) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524493969) (lf 8781316788803793485836) (lf 97318524493969) (lf 97318524493969)) (lf 9298154428528259072156) (lf 139105067180253)) (node (node (lf 10671562903) (lf 1117024664016584800) (lf 10671562903) (lf 10671562903)) (node (lf 16845856923) (lf 7305703364793423233038) (lf 16845856923) (lf 16845856923)) (lf 16443580645) (lf 3244301)) (node (node (lf 105014032031887) (lf 11811577904) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 8781650059574266019860) (lf 1630279) (lf 1630279)) (lf 1639370194860933164) (lf 3424599))) (node (node (node (lf 872488965) (lf 774711504548495400) (lf 872488965) (lf 872488965)) (node (lf 128655344107682) (lf 96766150443016) (lf 128655344107682) (lf 128655344107682)) (node (lf 16443416725) (lf 14898937936) (lf 16443416725) (lf 16443416725)) (lf 16443547861)) (node (node (lf 96216999387271) (lf 9150359765465805717532) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482931) (lf 8707655913298387664908) (lf 1482931) (lf 1482931)) (lf 140202833862871) (lf 115457138711704186634616894)) (node (node (lf 101165338640532) (lf 9127223304) (lf 101165338640532) (lf 101165338640532)) (node (lf 16979959965) (lf 1044913185855504398) (lf 16979959965) (lf 16979959965)) (lf 131407143297191) (lf 3277083)) (node (node (lf 4362313753) (lf 1466448) (lf 4362313753) (lf 4362313753)) (node (lf 15638012041) (lf 999883785980477466) (lf 15638012041) (lf 15638012041)) (lf 69826438291503) (lf 3539303))) (node (node (node (lf 2617368583) (lf 131954281414720) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 130851011411976) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376087635) (lf 140752253354076) (lf 6376087635) (lf 6376087635)) (lf 141303956185273)) (node (node (lf 96766755176584) (lf 9297933724652820332584) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564851) (lf 122055186694156) (lf 1564851) (lf 1564851)) (lf 70925010329681) (lf 70927023841401)) (node (node (lf 1946378261) (lf 12013633548) (lf 1946378261) (lf 1946378261)) (node (lf 12953575583) (lf 6493947549655459119124) (lf 12953575583) (lf 12953575583)) (lf 136905372803303) (lf 3178801)) (node (node (lf 6778429475) (lf 16577839214) (lf 6778429475) (lf 6778429475)) (node (lf 1941709) (lf 8781650062872800903194) (lf 1941709) (lf 1941709)) (lf 9372026984762365821102) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 6346436649659320827928) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131404458762415) (lf 5682236762817187397644) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725987057755) (lf 8781695135152958406748) (lf 68725987057755) (lf 68725987057755)) (lf 16980598971)) (node (node (lf 83418980732527781374738436) (lf 1135039058768003112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622745) (lf 5682263785514463297550) (lf 12416622745) (lf 12416622745)) (lf 15772459235) (lf 9482770506746634698944)) (node (node (lf 10537312397) (lf 135799618797588) (lf 10537312397) (lf 10537312397)) (node (lf 17248559289) (lf 8191246162823429537812) (lf 17248559289) (lf 17248559289)) (lf 8255283307) (lf 3350935)) (node (node (lf 15503515783) (lf 8707493781512778776584) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 122057602613296) (lf 14966972615) (lf 14966972615)) (lf 1153054011731804336) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 109961364504600) (lf 548871) (lf 548871)) (node (lf 1044936280432255142) (lf 9445399573259522048008) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14430134419) (lf 129755660517446) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450)) (node (node (lf 112710479126669) (lf 9150593950447406153752) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 84671790792716) (lf 132503030833297) (lf 132503030833297)) (lf 69825498701911) (lf 17249050869)) (node (node (lf 14429642899) (lf 806221308240166920) (lf 14429642899) (lf 14429642899)) (node (lf 12550840477) (lf 8560081961807954444302) (lf 12550840477) (lf 12550840477)) (lf 57731273482311) (lf 3162383)) (node (node (lf 122608365592719) (lf 1112510066051481648) (lf 122608365592719) (lf 122608365592719)) (node (lf 12027736550504384708614) (lf 96767358402586) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104127639781) (lf 3490139))) (node (node (node (lf 106501) (lf 864783497096069160) (lf 106501) (lf 106501)) (node (lf 7315267629) (lf 891787498379329544) (lf 7315267629) (lf 7315267629)) (node (lf 12618104422856248672278) (lf 17180917840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1040503)) (node (node (lf 927828394321764486) (lf 1080987066340999196) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482805) (lf 8191246158425383026700) (lf 1482805) (lf 1482805)) (lf 140202699579551) (lf 141304358985919)) (node (node (lf 85232590831888008332066826) (lf 1112510063367127048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1135012671697289372) (lf 129751902421006) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 9076870068535266164902) (lf 3211553)) (node (node (lf 1297071879068287000) (lf 135805256138832) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 647179) (lf 120956614574106) (lf 647179) (lf 647179)) (lf 13503584176538181550126) (lf 3441003))) (node (node (node (lf 10134560903) (lf 1035951069262037088) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994319) (lf 8707854069482969071624) (lf 34637904994319) (lf 34637904994319)) (node (lf 104576584825608357357961242) (lf 140752387571806) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153058410315186360)) (node (node (lf 10134659219) (lf 8265006128515753967656) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 140746884644876) (lf 1564823) (lf 1564823)) (lf 6510321745) (lf 70927023808577)) (node (node (lf 51129237069845) (lf 1044912087350706188) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325179) (lf 8117261028144852451348) (lf 17114325179) (lf 17114325179)) (lf 132506789388457) (lf 3375413)) (node (node (lf 6778429485) (lf 1112516666208354398) (lf 6778429485) (lf 6778429485)) (node (lf 15906480269) (lf 891809488611885104) (lf 15906480269) (lf 15906480269)) (lf 141303419363565) (lf 3506547))) (node (node (node (lf 110512261111941) (lf 900812294651707416) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226767) (lf 78074720927756) (lf 12819226767) (lf 12819226767)) (node (lf 12839492374438441861148) (lf 8781713150650979549278) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16846250171)) (node (node (lf 117108525703317) (lf 9371909854331165917228) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 8117234003248553295886) (lf 12416524441) (lf 12416524441)) (lf 1053968771944571042) (lf 3195139)) (node (node (lf 990878240020267148) (lf 1112485875318915098) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 1044916484390387732) (lf 581699) (lf 581699)) (lf 16040960235) (lf 3293511)) (node (node (lf 3825606697) (lf 6493893499862860808200) (lf 3825606697) (lf 3825606697)) (node (lf 14966972559) (lf 140749300564016) (lf 14966972559) (lf 14966972559)) (lf 679987) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907478728732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468579) (lf 84671522357256) (lf 11745468579) (lf 11745468579)) (node (lf 64327672045589) (lf 8560280150977884684358) (lf 64327672045589) (lf 64327672045589)) (lf 8389566565)) (node (node (lf 918828891648401540) (lf 1135039057694261272) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8855301943827497320616) (lf 8781343810401557757964) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 52232909938719) (lf 139104664527069)) (node (node (lf 1253401) (lf 693629112828510216) (lf 1253401) (lf 1253401)) (node (lf 16980074653) (lf 108861181181966) (lf 16980074653) (lf 16980074653)) (lf 108203214755541699262988326) (lf 3293455)) (node (node (lf 999903581552459918) (lf 13289021510) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575865450695) (lf 8781442897289941483546) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9298240007368016167084) (lf 3342685))) (node (node (node (lf 1122437) (lf 1134999474738790440) (lf 1122437) (lf 1122437)) (node (lf 1450157) (lf 9127460872) (lf 1450157) (lf 1450157)) (node (lf 1108007568553951430) (lf 1044957166320730192) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089207)) (node (node (lf 79724190736521) (lf 1080958479172468766) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154581) (lf 9395896332) (lf 16443154581) (lf 16443154581)) (lf 9371954918371161194654) (lf 140204578824415)) (node (node (lf 102815008776339) (lf 1112467182681440268) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592303) (lf 8707854072781503954958) (lf 4362592303) (lf 4362592303)) (lf 1621361843598311524) (lf 3227941)) (node (node (lf 1297089473536032792) (lf 16577691740) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1695949) (lf 130852219371546) (lf 1695949) (lf 1695949)) (lf 132507192058031) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1144037460319125600) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 8707863076682223829000) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832853147) (lf 130857722298476) (lf 14832853147) (lf 14832853147)) (lf 8389615707)) (node (node (lf 14161240211) (lf 1008916278968844328) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 8781641047976964751372) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 140752589668572) (lf 70926889394241)) (node (node (lf 6241361933) (lf 1112485874513608718) (lf 6241361933) (lf 6241361933)) (node (lf 1581121) (lf 8781343814799604269076) (lf 1581121) (lf 1581121)) (lf 136904835670185) (lf 3522869)) (node (node (lf 10773348927599370633220) (lf 5239505895649074839560) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 7449747535) (lf 8560181059691454447664) (lf 7449747535) (lf 7449747535)) (lf 141303419363505) (lf 3408249))) (node (node (node (lf 7379382255801213173892) (lf 9150341748868272947224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715618958) (lf 8707502790911056789516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 121510733455517) (lf 68727732019293)) (node (node (lf 7822122132367603810436) (lf 1080987067548958766) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 6493947546356924235790) (lf 1531963) (lf 1531963)) (lf 64328745951333) (lf 3547567)) (node (node (lf 6375596059) (lf 98416626106394) (lf 6375596059) (lf 6375596059)) (node (lf 15369674953) (lf 120956211920916) (lf 15369674953) (lf 15369674953)) (lf 16040943843) (lf 3342667)) (node (node (lf 7046897705) (lf 8559928836122088685576) (lf 7046897705) (lf 7046897705)) (node (lf 184724396580942) (lf 8781641067768174051376) (lf 184724396580942) (lf 184724396580942)) (lf 2007267) (lf 123154966773827))))) (node (node (node (node (node (lf 90117) (lf 131954280783936) (lf 90117) (lf 90117)) (node (lf 128104984289447) (lf 666607517010395144) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107603027) (lf 13288210502) (lf 6107603027) (lf 6107603027)) (lf 2023635)) (node (node (lf 221195) (lf 9297933715856727310360) (lf 221195) (lf 221195)) (node (lf 1369129474381430828) (lf 81373255860236) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8265136760400524181660) (lf 141304224768237)) (node (node (lf 2080579607) (lf 1135039060378615872) (lf 2080579607) (lf 2080579607)) (node (lf 2056379) (lf 8707556835206096961550) (lf 2056379) (lf 2056379)) (lf 15906676963) (lf 3326217)) (node (node (lf 52228882882575) (lf 1062947928685772826) (lf 52228882882575) (lf 52228882882575)) (node (lf 125358017413252) (lf 8560280123490093989908) (lf 125358017413252) (lf 125358017413252)) (lf 1941613) (lf 3293521))) (node (node (node (lf 1335431) (lf 756691608480841758) (lf 1335431) (lf 1335431)) (node (lf 102266259734690) (lf 8781343808202534502408) (lf 102266259734690) (lf 102266259734690)) (node (lf 14295916693) (lf 8781695123058330501190) (lf 14295916693) (lf 14295916693)) (lf 16712114389)) (node (node (lf 9961593105863866925062) (lf 8264898035527627112476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 483379) (lf 8117360102938608271372) (lf 483379) (lf 483379)) (lf 105785658228184424664121374) (lf 2089087)) (node (node (lf 101715094446217) (lf 1112485874110955528) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123805) (lf 8781541969884674048014) (lf 16980123805) (lf 16980123805)) (lf 128108608413863) (lf 3162395)) (node (node (lf 4362330137) (lf 1112516664597741638) (lf 4362330137) (lf 4362330137)) (node (lf 15638012103) (lf 8781541976481743814682) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 3342687))) (node (node (node (lf 1006706695) (lf 131953476108340) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 122054918258696) (lf 15906218125) (lf 15906218125)) (node (lf 6376104027) (lf 127558113624156) (lf 6376104027) (lf 6376104027)) (lf 13872528070710259515448)) (node (node (lf 792713258540826760) (lf 7084324435803647606824) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564857) (lf 1071933684510752780) (lf 1564857) (lf 1564857)) (lf 53332690051153) (lf 9445881518900173848766)) (node (node (lf 981886983818403986) (lf 1112497969007476748) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341871) (lf 8707908115977032499214) (lf 8523341871) (lf 8523341871)) (lf 136904835916005) (lf 3408175)) (node (node (lf 3557105699) (lf 15839158380) (lf 3557105699) (lf 3557105699)) (node (lf 1925339) (lf 9445723842328297963546) (lf 1925339) (lf 1925339)) (lf 9372026984762366017742) (lf 3285391))) (node (node (node (lf 1122313) (lf 8264843990133075312664) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 8781713103371979554824) (lf 16040468655) (lf 16040468655)) (node (lf 16846119067) (lf 8781650099156684619868) (lf 16846119067) (lf 16846119067)) (lf 17114833147)) (node (node (lf 46732801155093) (lf 9298167911833444024360) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705081) (lf 8707908114877520871436) (lf 8120705081) (lf 8120705081)) (lf 6913040483) (lf 9482770506747171700960)) (node (node (lf 10537361549) (lf 693635714461679636) (lf 10537361549) (lf 10537361549)) (node (lf 17248559295) (lf 891794095449096212) (lf 17248559295) (lf 17248559295)) (lf 1925227) (lf 3359035)) (node (node (lf 15503532199) (lf 8117197971152999383048) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 999895880608383024) (lf 7449862223) (lf 7449862223)) (lf 1153054011731837160) (lf 3375485)))) (node (node (node (node (lf 90119) (lf 711652313672171544) (lf 90119) (lf 90119)) (node (lf 128104984289417) (lf 8559955857719852957704) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698586323) (lf 120959567364166) (lf 14698586323) (lf 14698586323)) (lf 1859795)) (node (node (lf 1206988891270258698) (lf 1080969473886257176) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751783057) (lf 6493947545257412608012) (lf 106114751783057) (lf 106114751783057)) (lf 9298167940976408625308) (lf 16980599021)) (node (node (lf 10268893319) (lf 1135039062526099552) (lf 10268893319) (lf 10268893319)) (node (lf 12953542829) (lf 792711605111881742) (lf 12953542829) (lf 12953542829)) (lf 16443613413) (lf 3260685)) (node (node (lf 122606218076303) (lf 12013928496) (lf 122606218076303) (lf 122606218076303)) (node (lf 12027736550504854511682) (lf 9445732846229017837588) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1639378441399517228) (lf 3473751))) (node (node (node (lf 1409359877) (lf 783718703803252776) (lf 1409359877) (lf 1409359877)) (node (lf 128655344124066) (lf 8117360100739585015816) (lf 128655344124066) (lf 128655344124066)) (node (lf 1098999269653364884) (lf 15570108496) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443547829)) (node (node (lf 96217938927759) (lf 8264925057125391384604) (lf 96217938927759) (lf 96217938927759)) (node (lf 1532083) (lf 8781442889593360089100) (lf 1532083) (lf 1532083)) (lf 123710025162911) (lf 115457138711701987074490430)) (node (node (lf 101165338640520) (lf 12013600776) (lf 101165338640520) (lf 101165338640520)) (node (lf 864793395117523100) (lf 120955809267726) (lf 864793395117523100) (lf 864793395117523100)) (lf 9076870068535266394310) (lf 3293467)) (node (node (lf 6509797401) (lf 974928) (lf 6509797401) (lf 6509797401)) (node (lf 127556839325832) (lf 1044919782925271066) (lf 127556839325832) (lf 127556839325832)) (lf 13503584176538450182222) (lf 3228009))) (node (node (node (lf 4764852231) (lf 123158725263456) (lf 4764852231) (lf 4764852231)) (node (lf 15906218125) (lf 140746616209416) (lf 15906218125) (lf 15906218125)) (node (lf 8255168603) (lf 127558247841886) (lf 8255168603) (lf 8255168603)) (lf 1153058410315284712)) (node (node (lf 1204243) (lf 9371720700947792756776) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 127552744914956) (lf 1466535) (lf 1466535)) (lf 6510338129) (lf 70927023841377)) (node (node (lf 1946378253) (lf 9396215820) (lf 1946378253) (lf 1946378253)) (node (lf 17114341567) (lf 7305604288900155785236) (lf 17114341567) (lf 17114341567)) (lf 132506789404841) (lf 3211569)) (node (node (lf 3557138473) (lf 999920075568562268) (lf 3557138473) (lf 3557138473)) (node (lf 1679501) (lf 8781695098869074690074) (lf 1679501) (lf 1679501)) (lf 9372026984762097385646) (lf 3359091))) (node (node (node (lf 9740061028098481635332) (lf 6420223625954293252120) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221903) (lf 6493893502061884063756) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725718556701) (lf 9445777921807710224476) (lf 68725718556701) (lf 68725718556701)) (lf 17114816747)) (node (node (lf 83418980840616371454885892) (lf 9298275998224501112872) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526441) (lf 6493920524759159963662) (lf 12953526441) (lf 12953526441)) (lf 15369789603) (lf 9482770504547611443392)) (node (node (lf 121506572181645) (lf 12013699092) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559281) (lf 9932767252) (lf 17248559281) (lf 17248559281)) (lf 7449960547) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 8781280757807751200776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 127555160834096) (lf 16040714439) (lf 16040714439)) (lf 1153054011597586608) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 1008889889079164952) (lf 286739) (lf 286739)) (node (lf 1044931881915957384) (lf 6493947543058389352456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 981902380739747986) (lf 130855172161606) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389599349)) (node (node (lf 112711552868493) (lf 9298167903037351002136) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030800529) (lf 8117261023746805940236) (lf 132503030800529) (lf 132503030800529)) (lf 53332690001951) (lf 141304224653533)) (node (node (lf 10671546503) (lf 1112466082901360648) (lf 10671546503) (lf 10671546503)) (node (lf 16980074677) (lf 8707655914397899292686) (lf 16980074677) (lf 16980074677)) (lf 61029942616135) (lf 3211535)) (node (node (lf 855771350710796430) (lf 1112511165563125808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821735768159698950) (lf 8117360110635189665818) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507057823917) (lf 3178845))) (node (node (node (lf 172037) (lf 109962438246440) (lf 172037) (lf 172037)) (node (lf 59926672416781) (lf 108860778528776) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038389123694614) (lf 1044956066809086032) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 974951)) (node (node (lf 927837190414786694) (lf 9371954881531346681884) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825639445) (lf 8560181039900245147660) (lf 3825639445) (lf 3825639445)) (lf 140202699514015) (lf 141304358887647)) (node (node (lf 85232590957989897477251082) (lf 1044909887320383496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1135009372759752860) (lf 130851414065166) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 1908841) (lf 3277089)) (node (node (lf 1297089471254331416) (lf 129754385449040) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 745539) (lf 122056126218266) (lf 745539) (lf 745539)) (lf 140203907735787) (lf 3539307))) (node (node (node (lf 11208302727) (lf 131956428898400) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 8781641045777941495816) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967087323) (lf 129757942218856) (lf 14967087323) (lf 14967087323)) (lf 2056315)) (node (node (lf 10403094675) (lf 1080969474959999016) (lf 10403094675) (lf 10403094675)) (node (lf 2023615) (lf 8191345237617185357836) (lf 2023615) (lf 2023615)) (lf 8657838173) (lf 70927023611969)) (node (node (lf 51129237069837) (lf 1071955127001006092) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 8191048004439824875540) (lf 12819226783) (lf 12819226783)) (lf 136904835899561) (lf 3391797)) (node (node (lf 10773348927599370633250) (lf 1112519964743286878) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1695823) (lf 108863462883376) (lf 1695823) (lf 1695823)) (lf 132507192107185) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 8264898033328603856920) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452239) (lf 8117206980551277395980) (lf 16040452239) (lf 16040452239)) (node (lf 12839492372788973043740) (lf 9445795937305731367006) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16846119099)) (node (node (lf 117108257235077) (lf 8486511174787770613804) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622825) (lf 8559955861018387841038) (lf 16711622825) (lf 16711622825)) (lf 1876069) (lf 3227907)) (node (node (lf 1302559) (lf 891797393312735258) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1062930883168305172) (lf 680003) (lf 680003)) (lf 15906726115) (lf 3162443)) (node (node (lf 3288670217) (lf 78074452492296) (lf 3288670217) (lf 3288670217)) (node (lf 16040714383) (lf 8191345257408394657840) (lf 16040714383) (lf 16040714383)) (lf 111830139851395718072385586) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 864776900026302492) (lf 1106053) (lf 1106053)) (node (lf 12550791341) (lf 8117261021547782684680) (lf 12550791341) (lf 12550791341)) (node (lf 1531287651155091538) (lf 9445723866517553774662) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 8389566549)) (node (node (lf 918828892453732493) (lf 9298275989428408090648) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855234388183685070992) (lf 9445426597056309575692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 69825364451359) (lf 16980549869)) (node (node (lf 1677910025) (lf 693629117391912968) (lf 1677910025) (lf 1677910025)) (node (lf 12953493677) (lf 8117459183229922230286) (lf 12953493677) (lf 12953493677)) (lf 131407277777123) (lf 3326223)) (node (node (lf 999903581552427150) (lf 16577511494) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 963883583378350214) (lf 891797393983979546) (lf 963883583378350214) (lf 963883583378350214)) (lf 8855504637150434525356) (lf 3162463))) (node (node (node (lf 10000375941) (lf 1144006673993547816) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 999873890375827464) (lf 11879686285) (lf 11879686285)) (node (lf 1108007568553951382) (lf 1071978764487606352) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023655)) (node (node (lf 97316511015053) (lf 9371720695450234617886) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098979476296319124) (lf 990868890010124300) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9371954918371161129118) (lf 140203773386943)) (node (node (lf 120409073901723) (lf 806225706555179020) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523358271) (lf 8781641049076476379150) (lf 8523358271) (lf 8523358271)) (lf 13282196222757368004648) (lf 3309861)) (node (node (lf 1335331) (lf 14898937907) (lf 1335331) (lf 1335331)) (node (lf 1794253) (lf 8191345245313766752282) (lf 1794253) (lf 1794253)) (lf 140203907735759) (lf 3260781))) (node (node (node (lf 13355835527) (lf 131956697333860) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 8781650052977196253192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967070931) (lf 140753327095916) (lf 14967070931) (lf 14967070931)) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 1035937876733116456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 8560289126291302236172) (lf 4362543157) (lf 4362543157)) (lf 15101313244) (lf 70926620958785)) (node (node (lf 51129237020685) (lf 12013649934) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592305) (lf 96766955749396) (lf 4362592305) (lf 4362592305)) (lf 8855486620552901755048) (lf 3359031)) (node (node (lf 6912548903) (lf 5682227753418909384712) (lf 6912548903) (lf 6912548903)) (node (lf 5436465167) (lf 8707755012281399296048) (lf 5436465167) (lf 5436465167)) (lf 141303419347177) (lf 3424633))) (node (node (node (lf 7379454313395251101828) (lf 9297915701458217795608) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 8781289767206029213708) (lf 1450033) (lf 1450033)) (lf 123709890928845) (lf 70926889492573)) (node (node (lf 7822230220957885309074) (lf 1080987067951611956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1414164371814629402) (lf 7305604285601620901902) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7315726437) (lf 3383707)) (node (node (lf 2080563215) (lf 135800021450778) (lf 2080563215) (lf 2080563215)) (node (lf 15369576581) (lf 122055723565076) (lf 15369576581) (lf 15369576581)) (lf 16846282987) (lf 3178833)) (node (node (lf 7046766601) (lf 8781289765007005958152) (lf 7046766601) (lf 7046766601)) (node (lf 22549241934) (lf 8560289146082511536176) (lf 22549241934) (lf 22549241934)) (lf 2007251) (lf 16107307075))))) (node (node (node (node (node (lf 155653) (lf 131956428505099) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 81372987424776) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107619411) (lf 990900775847329862) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 1155085) (lf 9297942723055982067736) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430824) (lf 8559955859918876213260) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9298167940976811344028) (lf 141304224768221)) (node (node (lf 5838725143) (lf 131956429357152) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 8781343811501069385742) (lf 16845856923) (lf 16845856923)) (lf 134706081112293) (lf 3178765)) (node (node (lf 52231030431759) (lf 1112497971423395888) (lf 52231030431759) (lf 52231030431759)) (node (lf 125358554284164) (lf 8707854076080038838292) (lf 125358554284164) (lf 125358554284164)) (lf 68726792478765) (lf 3342673))) (node (node (node (lf 1335443) (lf 1008893187614048286) (lf 1335443) (lf 1335443)) (node (lf 128654538801314) (lf 7305703361494888349704) (lf 128654538801314) (lf 128654538801314)) (node (lf 16443482325) (lf 8781713137456840015942) (lf 16443482325) (lf 16443482325)) (lf 16980549861)) (node (node (lf 9961593105864873598986) (lf 1080956280014962716) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 417827) (lf 8191147079233580695564) (lf 417827) (lf 417827)) (lf 105785658228184424395685918) (lf 70927023726687)) (node (node (lf 828746454143238280) (lf 891811141637423112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148121757) (lf 9445624756539425865742) (lf 12148121757) (lf 12148121757)) (lf 131407143526599) (lf 3195163)) (node (node (lf 6509813785) (lf 1112518863621029958) (lf 6509813785) (lf 6509813785)) (node (lf 13490512009) (lf 10335420442) (lf 13490512009) (lf 13490512009)) (lf 61030076833839) (lf 3514795))) (node (node (node (lf 4764803079) (lf 1008908580776837178) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 127552476479496) (lf 11879686285) (lf 11879686285)) (node (lf 6241869907) (lf 129757136912476) (lf 6241869907) (lf 6241869907)) (lf 141303956283577)) (node (node (lf 96766755192972) (lf 8264916056523206393896) (lf 96766755192972) (lf 96766755192972)) (node (lf 1515687) (lf 1152998479011381260) (lf 1515687) (lf 1515687)) (lf 70925010329693) (lf 9408965512754617893054)) (node (node (lf 981886983952621714) (lf 98415686582284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341855) (lf 9445777878926756741134) (lf 8523341855) (lf 8523341855)) (lf 128108608659657) (lf 3440943)) (node (node (lf 6778331171) (lf 16577822828) (lf 6778331171) (lf 6778331171)) (node (lf 128657491869900) (lf 8560289133987883630618) (lf 128657491869900) (lf 128657491869900)) (lf 9372026984762366017710) (lf 3309935))) (node (node (node (lf 9740061028098481635332) (lf 1080949682676662296) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 9445804897225986129928) (lf 97318524477583) (lf 97318524477583)) (node (lf 9224371956933029675162) (lf 9445732885811436437596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 46732801187861) (lf 9371954888128416448552) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 8781695091172493295628) (lf 12953526453) (lf 12953526453)) (lf 7181492323) (lf 9482770506747171700928)) (node (node (lf 121506572230797) (lf 1112473780288176148) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 108861583835156) (lf 141300197744817) (lf 141300197744817)) (lf 7449976939) (lf 3440955)) (node (node (lf 15503515811) (lf 8190984947447971807240) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 1044931877553176624) (lf 6375989263) (lf 6375989263)) (lf 1085498367919587504) (lf 3391869)))) (node (node (node (node (lf 155655) (lf 756688309945958424) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 8707529810309797806088) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916691) (lf 122059079008326) (lf 14295916691) (lf 14295916691)) (lf 1859763)) (node (node (lf 9887652997285959254020) (lf 131954818351128) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132503030849681) (lf 7305604284502109274124) (lf 132503030849681) (lf 132503030849681)) (lf 1826911) (lf 16980599005)) (node (node (lf 14429659287) (lf 1144046261780856928) (lf 14429659287) (lf 14429659287)) (node (lf 12953542813) (lf 96766553096206) (lf 12953542813) (lf 12953542813)) (lf 1099008067021611234) (lf 3293453)) (node (node (lf 122608365592731) (lf 11812134960) (lf 122608365592731) (lf 122608365592731)) (node (lf 12027664488512300269574) (lf 8781713109969049321492) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13429788191944845590572) (lf 3490135))) (node (node (node (lf 73733) (lf 810740301567524904) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 8191147077034557440008) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 15838576720) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 113810124972175) (lf 1080981568782778396) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466531) (lf 108861046964236) (lf 1466531) (lf 1466531)) (lf 122610245099679) (lf 141304358985967)) (node (node (lf 101165338624136) (lf 9127780360) (lf 101165338624136) (lf 101165338624136)) (node (lf 1135012671697354924) (lf 122055320911886) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 9076870068535266394278) (lf 3326235)) (node (node (lf 6510092317) (lf 2023504) (lf 6510092317) (lf 6510092317)) (node (lf 745551) (lf 1062934181703188506) (lf 745551) (lf 745551)) (lf 13503516619794991923246) (lf 3309929))) (node (node (node (lf 4765048839) (lf 16107765904) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 8191345235418162102280) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 129757271130206) (lf 6376087579) (lf 6376087579)) (lf 9445854497302812360888)) (node (node (lf 1812111379) (lf 1080962877890134056) (lf 1812111379) (lf 1812111379)) (node (lf 1466519) (lf 129751768203276) (lf 1466519) (lf 1466519)) (lf 8657838175) (lf 70927023841345)) (node (node (lf 6241361947) (lf 16577036300) (lf 6241361947) (lf 6241361947)) (node (lf 12819325103) (lf 693635711844433940) (lf 12819325103) (lf 12819325103)) (lf 136904835915945) (lf 3309873)) (node (node (lf 6778429481) (lf 1112516666074136668) (lf 6778429481) (lf 6778429481)) (node (lf 15906611405) (lf 9445777885523826507802) (lf 15906611405) (lf 15906611405)) (lf 9372022478413690945710) (lf 3424627))) (node (node (node (lf 1188972293469052934) (lf 6641584554839210524696) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745419407) (lf 7305550241306580729868) (lf 11745419407) (lf 11745419407)) (node (lf 12839492374438441861204) (lf 8781713149551467921500) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816731)) (node (node (lf 83418980840616371656237060) (lf 9372080988917983051816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526425) (lf 7305577264003856629774) (lf 12953526425) (lf 12953526425)) (lf 15772475619) (lf 9482761497348356702400)) (node (node (lf 14832345237) (lf 990890334245060628) (lf 14832345237) (lf 14832345237)) (node (lf 141300197695665) (lf 990873288056635412) (lf 141300197695665) (lf 141300197695665)) (lf 8255299691) (lf 3162439)) (node (node (lf 1384489) (lf 5460875831733246869512) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 129754184122416) (lf 13893165199) (lf 13893165199)) (lf 1007699) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 131951597060120) (lf 548883) (lf 548883)) (node (lf 1044936279962468488) (lf 7305604282303086018568) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 140750776959046) (lf 1744981) (lf 1744981)) (lf 8121131109)) (node (node (lf 774704907479523460) (lf 9371954879332323426328) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607889) (lf 8559982881516640485388) (lf 132504104607889) (lf 132504104607889)) (lf 69825498701855) (lf 17249050861)) (node (node (lf 14429708439) (lf 806225706286743560) (lf 14429708439) (lf 14429708439)) (node (lf 12550774941) (lf 8781442890692871716878) (lf 12550774941) (lf 12550774941)) (lf 57731273252903) (lf 3244303)) (node (node (lf 999886538786652302) (lf 1112516663121346608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127008023060679) (lf 8191147086930162090010) (lf 127008023060679) (lf 127008023060679)) (lf 132507057627309) (lf 3195229))) (node (node (node (lf 9463472261) (lf 1008898685172187176) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 8117459179931387346952) (lf 7315234829) (lf 7315234829)) (node (lf 122609976631495) (lf 1062970465587003472) (lf 122609976631495) (lf 122609976631495)) (lf 974935)) (node (node (lf 927837191354318991) (lf 7895981169550786134046) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11363716797751741530132) (lf 8707754992490189996044) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9371954918371161194702) (lf 141304358887615)) (node (node (lf 85232590957988797898440714) (lf 1044909888327450632) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1135012671294636188) (lf 140747018862606) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 66527500755045) (lf 3326241)) (node (node (lf 1297089473536049180) (lf 135805524607056) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 876635) (lf 127553684439066) (lf 876635) (lf 876635)) (lf 132507192090799) (lf 3178861))) (node (node (node (lf 13355786375) (lf 1117015862554853472) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585039) (lf 9445723832432693313544) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832853203) (lf 130857453863016) (lf 14832853203) (lf 14832853203)) (lf 8523849851)) (node (node (lf 14161191059) (lf 9298023796645367906344) (lf 14161191059) (lf 14161191059)) (node (lf 1368215) (lf 8560280119092047478796) (lf 1368215) (lf 1368215)) (lf 8657838161) (lf 70926889590881)) (node (node (lf 1946329101) (lf 1112519959240359948) (lf 1946329101) (lf 1946329101)) (node (lf 17114325167) (lf 8559982885914686996500) (lf 17114325167) (lf 17114325167)) (lf 128108474212521) (lf 3424565)) (node (node (lf 10773348923201055637508) (lf 1153057309192093790) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 5436465223) (lf 8117459201921619902512) (lf 5436465223) (lf 5436465223)) (lf 141303419363561) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 8412471985918548705304) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 8190993956846249820172) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441811996) (lf 9445804944504986124382) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9372081034554964132026)) (node (node (lf 117110136316053) (lf 1080987067414741036) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 8707529813608332689422) (lf 16711622809) (lf 16711622809)) (lf 59930430972003) (lf 3318163)) (node (node (lf 2080595983) (lf 891811142845382682) (lf 2080595983) (lf 2080595983)) (node (lf 811075) (lf 1071938082557263892) (lf 811075) (lf 811075)) (lf 16846266603) (lf 3195211)) (node (node (lf 7046832169) (lf 8117206978352254140424) (lf 7046832169) (lf 7046832169)) (node (lf 1071978770998018190) (lf 8560280138883256778800) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2023669) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 1008892088102420508) (lf 1204357) (lf 1204357)) (node (lf 15772016813) (lf 8191047997842755108872) (lf 15772016813) (lf 15772016813)) (node (lf 12544308438262509879316) (lf 8560289158177139441734) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389566517)) (node (node (lf 918828892453707908) (lf 9372062965723380514840) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8855301943827497320592) (lf 7305703363693911605260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 69825364418591) (lf 16980549853)) (node (node (lf 1677893641) (lf 1112473779482869768) (lf 1677893641) (lf 1677893641)) (node (lf 16980123829) (lf 8191246159524894654478) (lf 16980123829) (lf 16980123829)) (lf 128108608643271) (lf 3178773)) (node (node (lf 2080612377) (lf 1112510067527876678) (lf 2080612377) (lf 2080612377)) (node (lf 1035941177416278150) (lf 108861986488346) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9298240007368015970476) (lf 3211615))) (node (node (node (lf 1155205) (lf 1008900884195442732) (lf 1155205) (lf 1155205)) (node (lf 15906250925) (lf 1044909887320621064) (lf 15906250925) (lf 15906250925)) (node (lf 1108003719927611542) (lf 1062977062656868432) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023639)) (node (node (lf 97316511015049) (lf 1080987066475216926) (lf 97316511015049) (lf 97316511015049)) (node (lf 516153) (lf 999876089399083020) (lf 516153) (lf 516153)) (lf 9371954918370892693662) (lf 9445881521099734106334)) (node (node (lf 837756402579759250) (lf 1112473779751305228) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341791) (lf 8560289127390813863950) (lf 4228341791) (lf 4228341791)) (lf 1621353597059760168) (lf 3375405)) (node (node (lf 319523) (lf 14899142750) (lf 319523) (lf 319523)) (node (lf 1925325) (lf 8560280126788628873242) (lf 1925325) (lf 1925325)) (lf 140203907735727) (lf 3309933))) (node (node (node (lf 13355901063) (lf 136355549151352) (lf 13355901063) (lf 13355901063)) (node (lf 11879702695) (lf 9445732839631948070920) (lf 11879702695) (lf 11879702695)) (node (lf 16846151899) (lf 140753461313646) (lf 16846151899) (lf 16846151899)) (lf 8523833435)) (node (node (lf 1220629) (lf 1080980470076440616) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 8707863078881247084556) (lf 8120639541) (lf 8120639541)) (lf 140752589668572) (lf 141304358904001)) (node (node (lf 86322065875085) (lf 16577052686) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543153) (lf 8117360107336654782484) (lf 4362543153) (lf 4362543153)) (lf 9150634525732254580904) (lf 3424567)) (node (node (lf 6912598055) (lf 6493884492663606050824) (lf 6912598055) (lf 6912598055)) (node (lf 6375989319) (lf 8781541988576371720240) (lf 6375989319) (lf 6375989319)) (lf 132507057856689) (lf 3449251))) (node (node (node (lf 7379454317793297612932) (lf 8264916047727113371672) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365801) (lf 9445372553860781031436) (lf 26941189365801) (lf 26941189365801)) (lf 123709890928797) (lf 68727329366109)) (node (node (lf 7822230218758660702340) (lf 1080987068354265146) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414197357364863026) (lf 84671925010446) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 7852630117) (lf 3178761)) (node (node (lf 4228112399) (lf 12013748250) (lf 4228112399) (lf 4228112399)) (node (lf 15369674957) (lf 127553281785876) (lf 15369674957) (lf 15369674957)) (lf 1958123) (lf 3211601)) (node (node (lf 57728186064937) (lf 5682263782215928414216) (lf 57728186064937) (lf 57728186064937)) (node (lf 184724396580942) (lf 8781650074967428808752) (lf 184724396580942) (lf 184724396580942)) (lf 2007219) (lf 131951596077067))))) (node (node (node (node (node (lf 286725) (lf 131956428505155) (lf 286725) (lf 286725)) (node (lf 101716705222793) (lf 8117233999950018412552) (lf 101716705222793) (lf 101716705222793)) (node (lf 6107586579) (lf 999907975236288582) (lf 6107586579) (lf 6107586579)) (lf 2056419)) (node (node (lf 1206980094170578948) (lf 8264952076524132401176) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381414440) (lf 8707529812508821061644) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9298167940976811278492) (lf 17249050875)) (node (node (lf 10268893331) (lf 9371981940512506298464) (lf 10268893331) (lf 10268893331)) (node (lf 12819325083) (lf 9445426598155821203470) (lf 12819325083) (lf 12819325083)) (lf 15906709733) (lf 3195149)) (node (node (lf 87421577519247) (lf 135801497845808) (lf 87421577519247) (lf 87421577519247)) (node (lf 125358554316932) (lf 8707863083279293595668) (lf 125358554316932) (lf 125358554316932)) (lf 1639378441399517284) (lf 3490133))) (node (node (node (lf 89070240841860) (lf 131951999713310) (lf 89070240841860) (lf 89070240841860)) (node (lf 128655344124076) (lf 792708306576998408) (lf 128655344124076) (lf 128655344124076)) (node (lf 14832803989) (lf 14764703824) (lf 14832803989) (lf 14832803989)) (lf 16980549845)) (node (node (lf 87420906365063) (lf 8486276978811053899804) (lf 87420906365063) (lf 87420906365063)) (node (lf 417811) (lf 8560081960708442816524) (lf 417811) (lf 417811)) (lf 123710025195679) (lf 115457138711704186634747966)) (node (node (lf 84122707067016) (lf 135798813491208) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980025517) (lf 9530114062) (lf 16980025517) (lf 16980025517)) (lf 131407143526567) (lf 3244315)) (node (node (lf 6510092319) (lf 655411) (lf 6510092319) (lf 6510092319)) (node (lf 128106595147913) (lf 990876586591518746) (lf 128106595147913) (lf 128106595147913)) (lf 69826438324271) (lf 3457383))) (node (node (node (lf 1543626759) (lf 131953878761530) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 129751499767816) (lf 15906250925) (lf 15906250925)) (node (lf 6241869851) (lf 130856648556636) (lf 6241869851) (lf 6241869851)) (lf 136905641238713)) (node (node (lf 96766755192968) (lf 1080958479843557416) (lf 96766755192968) (lf 96766755192968)) (node (lf 1515671) (lf 120955675049996) (lf 1515671) (lf 1515671)) (lf 6510338141) (lf 2105473)) (node (node (lf 1286173) (lf 9395658764) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 8781713106670514438158) (lf 12953575599) (lf 12953575599)) (lf 128108608659625) (lf 3457327)) (node (node (lf 3557138467) (lf 15973376110) (lf 3557138467) (lf 3557138467)) (node (lf 1810637) (lf 8707863086577828479002) (lf 1810637) (lf 1810637)) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 1188963496369373188) (lf 1080950782188306456) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 105015240155279) (lf 5460875833932270125068) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810525) (lf 8707908158857985982556) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 83417800140907063963435012) (lf 1117024660258488360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 8781713105571002810380) (lf 12416622761) (lf 12416622761)) (lf 15504023779) (lf 9482770506747171569856)) (node (node (lf 14832345243) (lf 1112497969544347668) (lf 14832345243) (lf 14832345243)) (node (lf 12953526449) (lf 8117459186528457113620) (lf 12953526449) (lf 12953526449)) (lf 7315742819) (lf 3522875)) (node (node (lf 15503581351) (lf 8559919828922833928200) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 120958090969136) (lf 7449731087) (lf 7449731087)) (lf 1153054011731837104) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 774702708455473176) (lf 286727) (lf 286727)) (node (lf 828759099802173576) (lf 8781316786604770230280) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698602707) (lf 127556637229126) (lf 14698602707) (lf 14698602707)) (lf 1728691)) (node (node (lf 95118293082253) (lf 1080987066072563736) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390276241) (lf 693631313797922828) (lf 97318390276241) (lf 97318390276241)) (lf 53332690034719) (lf 141304224719085)) (node (node (lf 10671546515) (lf 1135043461646352504) (lf 10671546515) (lf 10671546515)) (node (lf 12550840493) (lf 8117360104038119899150) (lf 12550840493) (lf 12550840493)) (lf 1892455) (lf 3326221)) (node (node (lf 122606218043535) (lf 16577331248) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027736546106338197510) (lf 7305703371390492999706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1639378441399468076) (lf 3539287))) (node (node (node (lf 1409392645) (lf 837761899331797032) (lf 1409392645) (lf 1409392645)) (node (lf 3288702989) (lf 8707655911099364409352) (lf 3288702989) (lf 3288702989)) (node (lf 52232641470535) (lf 15972810832) (lf 52232641470535) (lf 52232641470535)) (lf 991351)) (node (node (lf 783713206245908614) (lf 8486511165991677591580) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466515) (lf 8117459182130410602508) (lf 1466515) (lf 1466515)) (lf 140202699612319) (lf 141304358985951)) (node (node (lf 85231410240267290920763402) (lf 990890333439754248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1135012671697354908) (lf 127552879132686) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 9076843046387410583718) (lf 3178785)) (node (node (lf 6510092313) (lf 135804450734160) (lf 6510092313) (lf 6510092313)) (node (lf 876623) (lf 1153006175592775706) (lf 876623) (lf 876623)) (lf 13503584176538449985582) (lf 3391851))) (node (node (node (lf 9597689991) (lf 1008923973939626070) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 8560280116893024223240) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586587) (lf 130856782774366) (lf 6107586587) (lf 6107586587)) (lf 1121531563521933496)) (node (node (lf 5570207763) (lf 8264979106917989695528) (lf 5570207763) (lf 5570207763)) (node (lf 1564839) (lf 130851279847436) (lf 1564839) (lf 1564839)) (lf 70925010313297) (lf 70927023808609)) (node (node (lf 15944730714125) (lf 1044912086343639052) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 84672327663636) (lf 12819325087) (lf 12819325087)) (lf 132506789388489) (lf 3326257)) (node (node (lf 6778331141) (lf 1153057309057876060) (lf 6778331141) (lf 6778331141)) (node (lf 14832738445) (lf 8781713113267584204826) (lf 14832738445) (lf 14832738445)) (lf 132507192107241) (lf 3473779))) (node (node (node (lf 1188972293469052932) (lf 7084306412609045069848) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16040452263) (lf 639588118269378572) (lf 16040452263) (lf 16040452263)) (node (lf 12839366271999406669852) (lf 9445795936206219739228) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816699)) (node (node (lf 117108257235091) (lf 8265105209906579554348) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711688377) (lf 81373390077966) (lf 16711688377) (lf 16711688377)) (lf 15504007331) (lf 3162371)) (node (node (lf 14832345229) (lf 1153057304226037780) (lf 14832345229) (lf 14832345229)) (node (lf 1153027620231119024) (lf 999880487445594132) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13355992209000642732130) (lf 3227975)) (node (node (lf 2751782921) (lf 5682236760618164142088) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 130853695766576) (lf 16040845519) (lf 16040845519)) (lf 811091) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 756690508969213980) (lf 548899) (lf 548899)) (node (lf 1044936280432255112) (lf 693629114774667272) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 51132995624981) (lf 8191345269503022563398) (lf 51132995624981) (lf 51132995624981)) (lf 8121131061)) (node (node (lf 918820095555379332) (lf 1117024659184746520) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7084346957107568115856) (lf 8707556834106585333772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 69825364451415) (lf 17249050845)) (node (node (lf 14429642887) (lf 1112470480947937288) (lf 14429642887) (lf 14429642887)) (node (lf 16980074669) (lf 891790796914212878) (lf 16980074669) (lf 16980074669)) (lf 108203214782563847118798886) (lf 3260687)) (node (node (lf 999903581552459926) (lf 108863664291910) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044231) (lf 8560081968405024210970) (lf 127008023044231) (lf 127008023044231)) (lf 9298240007368016167116) (lf 3277149))) (node (node (node (lf 10000343173) (lf 131952670801960) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265060642828) (lf 8191246156226359771144) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 122609976533143) (lf 1153042459476590672) (lf 122609976533143) (lf 122609976533143)) (lf 2040055)) (node (node (lf 927837191354310790) (lf 8264916051025648255006) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622741) (lf 8781541968785162420236) (lf 12416622741) (lf 12416622741)) (lf 8265145767599913156766) (lf 141304358756543)) (node (node (lf 120409073885339) (lf 1071955126732570632) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 8560280120191559106574) (lf 1564735) (lf 1564735)) (lf 57731273498665) (lf 3195173)) (node (node (lf 1297089473536049176) (lf 14765416540) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12175328519692063621130) (lf 129752707727386) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203907735783) (lf 3195245))) (node (node (node (lf 10134610055) (lf 1135030261064368224) (lf 10134610055) (lf 10134610055)) (node (lf 11142112670088899641358) (lf 8560289124092278980616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16846135515) (lf 140753058660456) (lf 16846135515) (lf 16846135515)) (lf 8389615723)) (node (node (lf 10403111059) (lf 9371810772940340330536) (lf 10403111059) (lf 10403111059)) (node (lf 2023575) (lf 8707854071681992327180) (lf 2023575) (lf 2023575)) (lf 141302345490653) (lf 70926889590849)) (node (node (lf 6241361941) (lf 1112473779885522958) (lf 6241361941) (lf 6241361941)) (node (lf 17114325151) (lf 8707556838504631844884) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3506485)) (node (node (lf 10773348927599102148612) (lf 1112518865902731368) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 6376005711) (lf 8191246178216592326704) (lf 6376005711) (lf 6376005711)) (lf 132507192074417) (lf 3375481))) (node (node (node (lf 6198790635083801870468) (lf 1080956279746527256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131404458745999) (lf 8559928838321111941132) (lf 131404458745999) (lf 131404458745999)) (lf 123709890978005) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 9371954890327439704108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9150449853405299277976) (lf 8781316789903305113614) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7315693667) (lf 3449251)) (node (node (lf 4228112411) (lf 1112497969947000858) (lf 4228112411) (lf 4228112411)) (node (lf 14295867593) (lf 1153002877057892372) (lf 14295867593) (lf 14295867593)) (lf 1941739) (lf 3260747)) (node (node (lf 3825541129) (lf 8190993954647226564616) (lf 3825541129) (lf 3825541129)) (node (lf 184724396580942) (lf 8707854091473201627184) (lf 184724396580942) (lf 184724396580942)) (lf 2056437) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 131951865495580) (lf 1335429) (lf 1335429)) (node (lf 12550774947) (lf 8559982879317617229832) (lf 12550774947) (lf 12550774947)) (node (lf 14832804051) (lf 8781650087062056714310) (lf 14832804051) (lf 14832804051)) (lf 16980582645)) (node (node (lf 1171471) (lf 9372080980121890029592) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 792710505600253964) (lf 1466419) (lf 1466419)) (lf 105785658228184424664186958) (lf 16980484317)) (node (node (lf 3825410057) (lf 792708304630841352) (lf 3825410057) (lf 3825410057)) (node (lf 12953428125) (lf 8560181040999756775438) (lf 12953428125) (lf 12953428125)) (lf 131407277777095) (lf 3195157)) (node (node (lf 4362330141) (lf 999907980940656710) (lf 4362330141) (lf 4362330141)) (node (lf 1035945575462789254) (lf 8191246166121964421146) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9298226494919463764140) (lf 3277151))) (node (node (node (lf 1220741) (lf 131952939237420) (lf 1220741) (lf 1220741)) (node (lf 1417357) (lf 1062924286098538504) (lf 1417357) (lf 1417357)) (node (lf 1108007568553853078) (lf 1071984262045827152) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2039929)) (node (node (lf 97316510998665) (lf 6420241649148895789096) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123072213014) (lf 1044912086343876620) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9371950412022486253726) (lf 9445881521099734106302)) (node (node (lf 981871590655615122) (lf 1112485874379390988) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341883) (lf 8781650056275731136526) (lf 8523341883) (lf 8523341883)) (lf 1621361843598295080) (lf 3440941)) (node (node (lf 1368227) (lf 16577708126) (lf 1368227) (lf 1368227)) (node (lf 1794255) (lf 8707854079378573721626) (lf 1794255) (lf 1794255)) (lf 131407411994799) (lf 3342701))) (node (node (node (lf 13356032135) (lf 138554572406908) (lf 13356032135) (lf 13356032135)) (node (lf 12819243183) (lf 8707908112678497615880) (lf 12819243183) (lf 12819243183)) (node (lf 14967070875) (lf 8560289170271767347292) (lf 14967070875) (lf 14967070875)) (lf 8523833403)) (node (node (lf 29138736029715) (lf 1080987067146305576) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362543145) (lf 8781650055176219508748) (lf 4362543145) (lf 4362543145)) (lf 17181712606) (lf 141304224686305)) (node (node (lf 10537361557) (lf 1112516660839645198) (lf 10537361557) (lf 10537361557)) (node (lf 8657575985) (lf 8560081965106489327636) (lf 8657575985) (lf 8657575985)) (lf 9150666052579047833768) (lf 3473719)) (node (node (lf 11342766243) (lf 630578719991365640) (lf 11342766243) (lf 11342766243)) (node (lf 7449731143) (lf 11811815472) (lf 7449731143) (lf 7449731143)) (lf 141303419347121) (lf 3187075))) (node (node (node (lf 106507) (lf 1080958478769815576) (lf 106507) (lf 106507)) (node (lf 35737416622125) (lf 7305577262904345001996) (lf 35737416622125) (lf 35737416622125)) (lf 139103053717661) (lf 14020102025499227619436)) (node (node (lf 7822230220957683957892) (lf 1080987068756918336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564859) (lf 8117261024846317568014) (lf 1564859) (lf 1564859)) (lf 130307766132963) (lf 3211529)) (node (node (lf 6375596047) (lf 990890334647713818) (lf 6375596047) (lf 6375596047)) (node (lf 125358554317000) (lf 129752305074196) (lf 125358554317000) (lf 125358554317000)) (lf 1925347) (lf 3244369)) (node (node (lf 57727649128457) (lf 6493920521460625080328) (lf 57727649128457) (lf 57727649128457)) (node (lf 22549364817) (lf 8707908134668730171440) (lf 22549364817) (lf 22549364817)) (lf 2056439) (lf 131951596429336))))))
set_option maxRecDepth 524288 in
private def p27511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a06dc2af01b514be31d852e8a5718ec2954c7b8c7631ea296c63b0a5914c631d853099330fac64c4c798c7a31e221cc63d087110ee31e843a887f18f421f460d87e636ea302c6050c19154e2a98ccc8f87016c1f68c9e8f3f1f0c3cf4cff80fe053c0668cff01193756012821f0285374e1f583c49b6f115c6db4dd187720efc24147c584ca0b623d0c7a10f89373e28085090c2137361d583829b971a942d74dc98386039a6a1c3f31a85014e02880529b8f08ec04d4dc180fe3702029c05305b137162b285ae8a73144c29c4dc3857e1d743ee874504b137060148dc08e071da43814dc187f61df438380869b7f15f413182249b7b011469f4dbb80b209d40594db9830e0b626dbc4550c21302660483dd07be30ea6bbc20d05b11d8615f876b0ec11c963f087248f9715fc6bb47958f961e526dac1ff00d936ce37f87078fc21c1a6d8c0291b3536be01080b09b5b19b43604cc1805207fc0448cc1050d351e0148d4691d723ac47186cf11d936ae027803700ed36a61398c809b4f181c2bd852f0b99369626984708b6b16d405a4da384e615f4112443d8c7a10f26d0c57d044d1d3e3b4874e9b3f10243084d9d8baa19243724d9b83fe32826b4c6b31ad135fe139857d1afd36661d48d189b2f362c3084d9582120bc26c9c46f1b1b35b43be4d578316355a3dbc7b70fc21df238fc3c71b1901be3f0871e80db01bc000806c9b1b36342404d91884a107c2bc4d8f821231f26c6c425083e360267dc63d19f51c863ea87208f131f743c44d8b8afe0f126c4c5810afe1842391c7230fbe1cba6c3c04f017202ca6c2c2731acd360e0278035017201ea39ac7690e6936062bc83c499f318f467c45798af615e43084d7f8456008c05b4d7d850606d41268173016d302660f8c0907c6301a60fc3d907ae307a6bdc45d0af60f126bcc2f9045135de0e0822a8b6b16d41e24d758d661722680c4531ac90ec61d883ad1a0135ce00e81429ae3117c0a2470f8ed21c3a6b7c5d50d5a1722399c7c30e6535b63f087949ad707cc0344d698baa359e2be85c89acb15f41e24d5d8e9635726b1c04f0191358622986b309ae12ea6afc04f017202c26aec1f3050d33960698ce49ab700a46a74d598afa08aa6abc0d31aab117c09f4d53805202226a8c74d0f05353e1d78d2e9a9b18f431c84be9a9718f431c84b48c1b0b2c306852c9a93175c2e34d47810e1c1438387df0fc21c8c37f8131001a01a26a2c4d51891350e13580b29a83133c60a4d3f805201a269ec301028134ee0a58d17019a33fa394c7c30e5134e62ec85c89a6f13445634691807201f2343c6870d22184269ac055074a0e72699c1f5198d34c60f982809a5f34ac0444d2d855e0ab40134d2b9912162a694c2331989349e2688c409a4b0f6c5964d2387ae3032662c02903fe3312690c51f07460e720d7c119035e01f40f682869a3f09cc059474d8f421d3268ec3d10139077e64182d9073a0e7c0ef83e9004e104421d4d1b841a048c03e4d19807e0f1c213838099670f346594d1780fe00bc0aa808685e301ec03c82f10251345626883fe8f7b00bc0468c890b1116ee3d087bc897b0f2c04e44b9897a0efc25c45b38b7616cc1e24d13822210ea675c63906a233aa360c6390d811c4638887df0df91de63bc83b69a230224687c3f91a1b1c3c3b487849a171c2403487018faa1c02684c7131a0f1f843db4d0582b22e4a3f6c7ef0fd9340e226818102613406066813099ff04c467ecc8d0e0933ee08a8cf9881210f267bc76f0faa1c523b1c79b0fbe1dea3aac7ef0ec51bde3aa82fd0dee1d9267ac1e30a5d33ce27f86108c9b18dc2a9864c8fb70d241b7475986aa171a37cc6f90eb10ad615082b483331f743ed4195832a0b440cc4cf1836633be38387cb8fc21cc23e4cbbd02962b523d3c7c90f4d1bee37d87cb0be533b6273852e8ea71f9c3a94ceb8cde1b02674c62b05770aa415d465b8cb60bf2673c6630d7d339622c813e99c718f408684090875333631b862119993386303850c99bb18dc66e4cdf8c760794277852c825b17dc304842a824f04b4163812699bb0bcc311864e99b7034c09f4cd9807a025a66bc03b012d1eb61b6836505b11bd637a87ac99ab0f3c01d816b012d1946177865098ff00f463f4cd3807a0f2c04c4ccf999e0b4436147f58fea1d1e3e4874699a304340954ccf8c7210ec30486bc842f078c298421384260b1410b4ccd85e6193a665c1e709ce14b2664c6210c95331e018822f198b0224661c28119831c1c3f0874a997f02c4059807b00f204541a982f1190532f613185c699771c2c3cbc7c30f2d32e627d81fb03a932de2058610996b00b40fd8068996715dc1e24cb18ae20f12657c1c10c2132b6121859a8e771e8439d4cab88b61842654c04b194f094c0514ca588be0f12643c031190e022603f8088994707cc650c04500d1028e04080a2993f09840594c9d841601ea64dc2f104211db6176836e8eb71f7c3b64751857e1d443f7875a9933008c64bc51f0739325608e81b29927012c0514c918e0a323e3ef8710991b1f7c3914c8b8e4a1f843894c898f7a1e843864c8783aa1c2439cc7d50e71321627d858885fb0a8c17e4401880210c2641c63b03c60b62640c3f3016d31fe1e5838298fb0bb40954c7b83c614b263cc10d087531de104820305b1) (q (ReplayFast.packedGroup 6 0x8ec04c4e2f81060dc40258175003238ba776c3a51a313b9e02780bd0f8a340c7734eeb879a166a774c0af030e062468182d91dcf048c6d54ee58aca162264fc04f193d35de1028d769dc71c1c68b4e17888e3b2c2638c8d1c2d3b860bc87e09dbf18942864edd830e10ea76dc45319653b661f1875c8f8b02c43e280b284eb09d413b82d89daf063c0c882d88f8b0d4c3e24e45898e391264fc0bd193d3b560b080d302853a9607f81871d493b4e06a8ed1886a104a767c11903653b363b385f29d9705e422681309b9337243774e6782aa399c750405980ae016416c4df387be37ca6dcc1891b713b263c387ae9d8f3a2c1e24ec58ec21e3c2188401088a11ba761c723036538ce22381751c6604c2760c0cb01d13afe2e485410b993af635984e09d773acc0d987330e2d35fe0b08d7e9d73017c16c4eb387ca3aca75bc1750762028275ac0cd01d13ace0bf80a09d63012c1f0817502963abe0508c91010d3ab606581449d5715c46524ea983f63282753c3a5007e109c07c80ff02123a96174812a9d47010c0334ea1823a019a74fc57d1949325e1f58c969d3b13142364e9987a23a6274dc225003e027274cc24301393a5e291839e9d2b08bc0444e93838213c20e4c1c901d51f7e0c087de9d230f242838cf484bb09741124e8f81ee18b407c4d1f87e6347a746c3df0a260e2a745c5751d1315cc3084e87847a36fa742c38f049a143c2e34e838e1e1de2740c271016d39fe6db86110aea0f1273ec273045539ee1e483c49cf333342e34e77847a166a6f1c57107d6173c6f14e759c261c440324e6187ca3982080c5711ba503ee080801d01f539ce11781f31ce3354c6d98d3e9cdf15dc11e82249cdb003c64345918792140c28583791b6e12242c883c49cd711843084e659b66022234cc3cd0b2e1a646db83c49b6339946d84e6982e6053c7184e639cc6021a733cdb3010d39966d98d529cc71c2438080669cc306040504e5f8aee1dd611e8e3c8ed3090c04c46578cae1da43ba4e5d9922324a71dc0391c75396e1e68e598d26165a72bc7130e0e022a72acc910119394e37686eb1ca3198c3624cf38a0a33ca727c4e70a591e9e1dc83c10b350afe3d382be9c9b102421d4e4b8ae2174c2cd4e1387ce384a1dbc729076d39262b885cf0b35391e22381349c8b110c2374e438e1e021a657c13708c2118c65782289c830f24285859f0c4e0e1a71fc75b0df938f61e485dd0a0e166a71dc3a500aa01e225ac6b3096938e60668151026138de0878113004d38d664780a09c671ca438b80a09c6303340984e2f8e260282716c6770b1938ae33d858e9c5308ec6df4e278a3e0e62712c1bb1ab1388e27d853c994b0fbc6524e218702387e314850c9c3b13cc20a83869c3701540134e198cf6162a6bccce307351c9e066844701021bcc12680a30e261c9400c8df5037635e2379c225044e06ec17c86f30e4e04d270bc79308dd38561e58cd89c27010c6534e118f220e8c00d83849c1f10b41c94e0d87da016c705c24d016d382622381329c0f108c30847f78ece1fda702c03f070d380e1da84709c030e8c1c04dff803e08926fec6210a86139c2864dfb807201541d2807a9bef32342238df7026137e66468447026a37de00a875c9beb111c06681349be7144c1c74df18a1e1a8c2d54def8be637b63b382fc9bd700a40434de9878e00fc21383869bcf0e8c68c4de587d6378e28f85c69bc311343ef4ddf808602826eec2331aa5376e13580b49bb30fac1cd41c983921bba6ebc043014536ee1e082249b4f0fb402d8d1e9b0b0fb402d80b69aff034c07c4d6f8a4207aa6b0c0890002028a69dc25319251f460c087d11a4300340504d1b8aca094c2d74d1380b61e42681c201040e0b6267fc3ed00b602c2667c043197f1c1464780a2983f0f1c67a4c0985f21fbe1f98d7e8fcf098405b47e5809e32fa2ffc5ff1b4d1f860418d3a8f7b01fc3de47df805e33fa3eec3d507f516d61f985b48fab15ec6b747d3806e346a3e8c0831a051f3e31c8cce8a3318cc28c45178c66145a17dc2a305f510ce31a8432886318d421844018c6a1002321c62f0c851aa631886a88d5718c435546a78c621a9a1c9c371072504be041812e826b020c09a4133810604ca1c5c37107150e461b88390871f0dc41c74131810604c2052c0810149028604080a0871b0dc41c6408780fe021a045c07f0115023603f808c8f9b1e9460447c187e636123d2c3d5183d1e461f58d208ed70fbc6b047678ed61d9a3b4c7dd0f211bc63ee86f08e5b1da4396471b8ed21c6a3afc7e10ebd00663f080188e6f1f8439b44518f4a11423c6c7a50f191e1e3d287868ee71f9c3b947b38fce1f923a0c7ef0e811bce3ea86f28f571f543d5476f8faa1dba3aec7df0eb91bbe3ef86ee8f631f7c3e0479b8fbe1e6a2f9c7d30be51ebe3e885f28f231f342f947778f9e17ca2b7c7b30add1dd63d8856e8ee71ebc2b744518f2211421dbc777076d1d7e3ba83b68ebb1dcc1db42bf8ebe0afa378c75d057d006637880188de71bcc00c46ef8dde0062649c3e10102324a67ac039070533b631d8cf499cf1044689464d8c72339a179c2f30c99333631d8cec999318dc66446518c6e1942665c63b1995085e31d82168d7b18e435e46c58c721b1235fc6390d7d193e31b864e8c9718dc32546c38c72) (ReplayFast.packedGroup 6 0x40fe02d8783207e1e841da85aa8b5f16bc051505d809637ca82dc26b01763e6282ccd8d08e13d567aa83f6a0af011c0bd80a09ecb3d9403345af8e321e842d750558046337c1ce4ea9805a3aa271fc3df20551e8e02a839c8a57139c295471b8f461c6c050406b9c7e01aa829c22320a300940a1504f87b6010c1fd904d8e0601a269fc3fb0e0634fa825c7dd0e0636f2824c145004a088a650c045194238fc6f9504782be355a822c0d1024203f2821c1530261410626890011ed940fe1f687830ef61e843cd84a3093e05cc21680b70742093428785b0a07b130c1eb83fc9eef0eec7bb451980720e12271c1db09c6146281dc17f1fd135261f9826b1a9140e60be8ddea06f0f641fe50358602089a819c571079a3e446d683c48fe71fcc3544e858096323c3ad8e8501453c8e05d82611e46026400d801f1b7602ca791c26107720ef46ff8f2281370f44125809aa063111c0a68130a05f1edc2c4502d875233d278dc4430f36323c2638eb302fe010478d502b808a0e3a814c6770b0d409e1198088a04b140c2858db70901408e1d782350b1140861198d4ea03f045421d4e43821a0bc23ccc4711c861e6280ec6270855406e67e8086a033056465dccbb0115405e0828400a02b0b743214e9780be3a5a75cc05d1d71404e1e58380a02300bc0438d0d0fb9403e0398126a01b00f41c3500b80860f6c7b4cf6900cd4026012801f01f923ee46f81cd11f5401e3c083f8a00b343c04350038afa374a800c7070efa0ffa7ffc05b07da0e6a713c3eb1c4d04ae16882c302553ff61cd83e909bd3fee1e383869ff31dbc1fd4ff7878e3fd601c8386871b0f841c64ff387b60fe27f8c1811bbd3fbe1e3837e9fdb05b407d4feb86ae1b0a797c3cf02de0272079c43d1e5e10ea077c0f301de009a7f4c0431eca01a27ebc0cd005e3f5c09a4fd181ea3f42083c10b020e009a7f3c3db01453f96280851b1d251f466468c8f07ca1f427f1c7290f013f86383877d07f53f7e2e88f929fbb13fc6db4fdb855a07046db4fd98a4a0e827ebc7290e1602327eac3c3077e18ec31c85cc9fa7043c0134fd18c5a0aea7e7c353069e35627e6c6810f661fc27e5c3db01493f261ed83fa9f8f1be43f54fc58c7618e42e14fc3808601a27e0c3c30776027400f82289f7f01741ce4fbd80863e52030c2cd00c234b27ddcc8f19253ee6029807c9f6f15941ec875c9c6b010c71a87049a731acc69c4fb582e610b42524fb38466162a760c1191d813ec60a9844702613ebe0ad8fa1197732ec2374fad88860f5c3af448b80960e3a242c4850776122a37fc1490dfd3eae1e1813b0455044e089810900f1361e01a8d869b8f05bc6e34d2b9a5602321c6c04b07193ea601c83a50fc938e62238e389f4f15dc1144d5f87e2357a07bc123056e03da7d2c3bd07760c047d1c143004a08a27d0c02f02b6021a75bc04507191c7608e8149019a03a438e8c8f191a3ada7cfc0d31e170c040a14d8787a23c2a2d0c3f31b0d16662cc83bd0b4116e62dc81e70a59199e332866707893e761d38055192d3e6e1e383c499bb154c66e8384991300c427d8c889f33016c1f680b29f2f19543534f9587b60fec7ab80a29f2715c42ce46638cc61b027c8c45307de0f127c7c0311f1b08d40444f8b8002021a7c4c3d907f53e1e27d8c869f0b3d5c6494f838a261dc27c0c0451eff3dfc6f947718a7a1bd43b84f7f8ede1f727bec1591e8e3d3a362c3570d893dee26783f69ef3158c33b859c9e1b3c3466d4f778786166a7bac24d19253dce26b84b49ee300ec0b5809c9d4300ac7504e078852381a7b7cf6d1a1a3d3a7b6c0291ed705640434f698e060fe27b3c459028512d61f784b49ecb38d437e4f63888e11ba744c5a10b3619947444f618a0e37a27afc5071c913d762ba8573084a107c3084f5b8b7616227acc4d102ea0f6c7a983f89eaf1c6c3c24f558eba1dea7a9c77b191e377a717c0cd1c5d3d460ba80a09e9f13441fc4f4d805a3d2e7548f498fba1c0e38187849ccf01140148e6688271184209476f8ede1dfa73cc5710ba609ac1f9860d1cf2166a7a3cd0d010d3d166c684749e870fc425b4f41805232262c48c8901113cfe3ee8f3d9a1a022279dc4470ebd3ce601780889d1f3a3c3084749991e1d22275c4eb09ce009c1cf839d07d2339a79bc4d7090d3cd61f2817f01493cce1f48ce29e63148c16c4f2f87d20e72796c45f03353cae2b885c89e53107c21d4e7d8afa39f23b4c3d10ed13c8e05d823b1e453c9e3e28f25831e02c2791c261013202cc1de802304493bf622e8efc9e43117422d8f049e3f012c1f080a09d230ea47484f1d8756346278dc4a1085a0e6a78cc3eb1b013c5e12980a48fcb0fb402a839d0fca0e6a778c0351de1329e1f38ca6812f0f3c0b280969e2b09341134f138a5a0e82787cf0f01d13c4624384830c4e19943084f0f801a019a337c0cd1d950d4633783510d7d3c361a781429e1702fc12480989e1310242154ebb82fe131c75d4f0788c611847824eef807a0f2c7774f058a06142c3084ddb8176376a781c045005637cc71f8ea09e0339147598eff8e361e6277ec58107893bee11d80c69d6f010c75b46ff8056010c75086ff0dfa1c946478eb69b2b365403c4ef982ea377a77bc1651de93bbe05d8eee9deb08ec04e4ef3807a0f2c778c0bf1ddf))) (q (q (ReplayFast.packedGroup 6 0x45863be8d14a2bf13445f3515d81a6065a87ecd15188933461f982730f8243f405b42e98c4203fc07c82e919a106a60d488a4a297020c8a54f3788a63cda8adc173026545661ec8a48a2af15942c5515589ae12028a9c6b90ce904d60a68134a21b020c88646fb8df61f5a8a8c3f30c7218ec8a7c27320bd453635185cca297111c7db40d781ae009a8a4c3d507ae2f5a8a3c4d117e545161fd8d51050102560b48094a28700dc09080d101f145060278da8a27f048c15b8feca27b057c0a1422b81660f041f88027045602bc09cc10f0271349e2658d269e630e9c3e98f31073944ee1fd83d7159144e61418e0d82e6383289bc18b1a7944d613b8d849fa70fb47e94daf87e2062c6d78144a26718840134e31829238c2896c44722591d2e1af874b1c5544c635985d50f81389617c8e249d370f3c0b7823f1d3544be07181b2a25b05342375073879e41ca895c277032232026b7c1bf1add44a61af84cd0369449e00f8d58a24b020c2238f4f1f6e1dea891cf4f1bee1dea048c45f03160fc413980b7016a008409f80911ac9448606b81449f8312ac6c24fa582f2113425043b7810611341db866e8e971d2c1434d73847e0c040b18fa51f8235cc04e474b9a0e1d2a0a0c16508b20502885c083221543a622f90e8a23f3c441e2511d9f9e065a09cc34f0272065a88dc35f050d40be81790969dab116476a511984ce02d41a4829ca22f05540a5815916a1438e25683a09e4b015c7924fd38c7618f402d83a09e7b111c2218a1c9cef0f641eb8c629b57130c2678a5c8fcb3cf41fd42658aee39da038c071017a3e64133826519fe0fb4027803721c636ac69681231dce439c302c63b074101c605e8f9904ce33fc1f686a7009e082c10387e500e20e741cd8605022a320a3f2c207041602f47cc826704ca33fc1f686a7009e34b43f290e7074218ec66f8fd2a22b091c83d4e7f879a39fa889c1591c8944461e685970786120286fc3b921bd443e1ef8eb6a21b0f5c885c44d0eb9039e08e8ea1001a039a884c0451be53c9e1f8804f017a3c9a883c44d02f204ca882c57704c2089a881c57704c240d2880c2af0556050a87fc4cb09aa319287ec1730d46128a87dc4591f3d43e62318e6aa1ef1c1c87750f587b23d3a879c5770b3d43c61dd83c30b3d43be3be903ca1db132c1eb8d0ea1d70fc405b50e981a60512771cee307fd439e31e811505b1198e34a8662a1cb0a6c14e82eb0429372e1f18dca9fa7013c68180711fa5438e0908daaa1c3042409450cf875e433a275c60109d538be1f08e2e9c6705347194caf878632ba753cea71a3137e60418df89bef020c6fb4d6187b6358267ec15319f940ee1f2903a9faf0f547a747df889a1f7a0a7c14f1fad322611a8c88a08b0f647bd4e17829a385a38ec02b0e3903de01b80f680c30b2c0304cf7848233da29bc0372089122e1f0848a89c714dc2714fd987d63f627f2c57f1fc9371e1e78dc69bb70fcc6ed4df582a237d27b8c3cf1ee1404e01e9012a01b0f2c8064e938afe3a4a7e8c2e91fa1339e0868cf88c4318f467342f38c420bca86fc3c10b3941ee1e6907aa1bb1bbc37e8068a1b70fa476d50d986be0a0a86bc5770b39435622184a0a1a715942d650d18b4e128a867c4430986169c81e87638ec6128a866c77d1e9d391e131903485470a9c1518e468eb31d642e14c7b89ce151c63d44bd807a12f2865c11d01cd33960b08ce4a1930e9467a50c788ae3c12862c3d52055430e22c81670911430611c82ff04be088a67bc57705fe089a654c04b07c233dc65450bf8a1e383c25b50bd846634367a78d0d20ed327601c83a919390ec60a483b09fc7425c7f1866ea177172c25150b99b6601b2775c5771dd5425e1eb9096a16f010c75950b58df61f8c340466f829219ba859c0bb1a853ad60a48eb4a163011475050af805a07cc82650ad8c46192a855cd6d1a0e11bc1da8588a153003c0ea4477883e11dc6c050a78afa175c65e50a58afa3522851c37108860f743ae4dcd807e3732803c46f07ae1e5c80350a18aee089284fc3e51e35427601c83a50701426e0fd802d209d3d4e1ed8f531e9d42660f9904ea12f132c1fc471b82fe0f9426384430e353b661ed8f4e8873102421c47f788863b62353c04f017a350a32fc22f0119172e19f865f05fa1fdc35345c58b960f042e2509581a604f2849c3c90a1942460868128a11f187415a50158c2e405230fc61f0c95423632a86a8a0870f6c71ace351bd51ece32186810f661f622d7c3e70b5d33f6223904319fa022a771cee30ef9422e0bf8bb2a113343404546f1a11204c2024c04700921bc2742c3e11d0942261d680a0a10f052c0ac8bb0a10b052c0aa8b4ea107177c34a859ca1031eb4372507f8e02019283ec17502f22cb283dc69f0b3907860a88a9082270d4c03c807b0226365409181e105b141e60258cf799ee37ca38dc71b09411d260528749050541de0ac808a8b4309cc2d04f859f0a1f7216fc28105be0a0a83ac23f1e5d41ce0b2809ca0e30c040c581409d2b00c474a4d3f87b6010c0ff8d3ea0df1164785469d8d3a184269ec45902ce34f2836c1f3045e0a1a7cfc15f1f3d41ae02d8026a0d3057466b50679c26094c8324ff187ca3fc2832c7490501418e1ac832c992b055c64a50618e060ffa826c045209a1f7282fc57d0b99) (ReplayFast.packedGroup 6 0x13341158ac9040213343e180bd009e32741158c4b076e3e243be877b0e0e1d6c6f98001010e052c0ac872b17750ede10084cd185208ae10087c304561f1455c8c9f1522241c563814d207a0edc3bd47c5817a013c64e8aca8e57109c89f87c4899b02f41f88f251e4e0b0c773422b8f860804246804f017a09840578c9d0d4e00dc1158cdf193e2104289890709b61cac61384cd098e08e414e88f3046a30b2420c04f015e05cc24683df120e136c61584cb0e5621042d28bb51886421c8914d038efa1c1c5aac031010d1f1602780bd084e05b448391430f89241e2138dd08f87013c10080370f3b034c013804f017a09840df8ee88e57132c42843b7991a1d6c4838eca840f464484b42019dde080405e92190402340c1db922504c22ae4565822d159a013c05e80af02e602cc1f883b90a260f7c5418ac9007236ec26591fb037e07b41038db9152219bc226872b0e4a1bd43ce853d242a13cc2ef8264842f13541fe42019a0608b40188201042e013c05e8261015e3e646dd801f037e47ec1038db91f12480c7a34217817a1f0c60142019a06085c13080bd009e02bc018822d0fba1df43838087007247ec10382011b72421210bcb55076e098401c80bd009e02cc1f880af0712489435382171852144c616829d09992d5668180bd009e48941168c2b04c202cc1f880af006200e48fd8207040236e489d8d17010e052c5aa4d03a1c20edc914826100722a0c05e804f01660fc40578acd1592425c3be87250cde2a440c481871a06091c8fd5229a452438289dc7070efa425c62550e195720edc130913a920f00346f944cd89be30c426686a51fd6241a10bc2170a6201dc16290e0a2772dac02780bd015e05cc9188de1185a44ec5d25231809e02f405983f1185148ae24b85aaa277013c05e80b3078208f481a43b7a44a48ac11680bd1f52013c11a83b709f62ae413080b3015e0f041f8913b156229fc81a8fe3151944ee289803923f607b429e86f50f0644ea8fdc07723f60a5a1dbc565150a2afc55983d906e2327c13083c107e240d41db522fa1da345a916c3d90fca00047bf522ba44a013c05e922b09f6098405983d307e248b477285bb0f06489c89d522d957213ec2b280310b121efc387808d02aa2daa915c0bd009e098405983d31856489c565522987b2489e01887e4a40b13ec0aa9204a44b02f40278c9ca4471edc7724095848a0252910c53d243f1eac3bf43b795b60edc54a521d87e23c9290dc3f1193d48663e18aaca42f0984737521589461a94568521387b20f5c56f51e582b24792908c6a510b1483e0a5815516ad33a60a58159174d0cb6674832ca41b04541d0429d848e177c14e520b845a40d26ddcc9f04c236ea904cfe11a2d481e255843aa40b08d42b287bc8d3b1a3434e50ff89a243fa901c15502962d2a900c15523ff05645b651fd847208928fdc10905da04a2210c42101aa03e28fcc1590296286a8fbc0431d4147d679681429a4305d46909030a3e7056452851f1861a0512829c30120a547be18081449b57135460a4a559b5629342648a54a3db08f42ce51eb848e166434d8e88a3d30f0c24451e787b22cfa7b2c3e51ec947960a58bbea3c713cc1324e8f8382042474751e182ea40c2189c31301fd477e1d3839aa3bb097c67b51db88be3e7a0d5c14b02b2288487d8a50834306840d58f648d071a0c30851d1991e47428ecc69f079a167a3d3c5dd0f4d3bae2ee8eeaa3af05fc78f5183855e460a6e8c16d1ba147560af8cda8abf18ec31b855ea3a70fc40c580b0997b15f465e51d1849a02928e7c7070efa3f22837c16720dd3c2e0b38f0aa39b05640aa8a06853731dc14d51cb8472471a203c40721694146180903504460f0c82851c984c635627f9c6b31acd36ce04487070efa1c1464783db1b66377c0d28ff29acf098c6b351c38bc2470a8e3cf9f078640d2677ccef010d47161308d84a3870dac14c51c187b61df43bd877f0e0e323c3808deb1bbe067475151bf8bc20a761b5829ca217158c88551bd846a463a8ddc7a10f063e228dcc4c907ed46de28f8e271f7e170c3ac843b0c121b028dac3e50eb946ce33d9156a363098c11c8298a35f07540dd91ad847236fa8d5c4a90b853d6e38685651eb546a602a839ea34f182435051a58a3a3a4a8d1c5650b0d3d960218f64a3430adc16c519f804a007c07f519d876a11b26d9cd531b663a8a64bc6370c721baa35ac3db0fc909a62f083eb0a3e1ad47df826918ed1ad62f083eb0a3e325c2af8fbf00be192416c826984d21ad42e2519b87d6147c853519980b60e6a8cbc1591b4b19ec6d251958c6218cc2d5519388b2059c243519182963d1a8c7c3d90fc942e60f990b91d2946261f18fa49ba30ee41df83f11ba24624244518d83e609346635131a26230528c5c16d0909462634b84dea30f03246d3515d81a24572869c0c91a3d406e0a5901b21a546161808d58a3070aa407e518188b20512869c14b1d95330e661902688a30f6486940cf819e0334228517f8a9617928bec3d718e145ee26a83fea2f30aac1568d58a2ef0adc07d517587c6442a8b9c42d02e643528b8c43d097d45be289853ca2db133c1ff516b8f6e163a8b4c11d16d5459e2b283df0eb91ebe2b283df0ebd1e363d7878d202d30260b98c08a2cb0d2c361516387b22fba228c4510f5d)) (q (ReplayFast.packedGroup 6 0x1c4093811d01da30c42f0886502e20dac0c582b19116069c43340ed8982114c332802b023a03b407482b10196003406680651b1e07b417b87e69bc3016c1f683a3073a143c0aa8d170e121c84380870d0f4200ac08e856500e23c3c20a8127102216b4446824d0a820a446ff4665898210541e38fef1f3612042848665135218424bcc2d90c921a1c37242f782e6062c0c881b112f2439c1ac864905ed363e5d7818b028a0d4425d49b5898e309a0e6c1cd03963b92489c3d92411104e130823901790d860d981730fcd04d60698ce502c23a946bf40679dde019a035d14b0ef5019e033806b07be01c44da8d8f026a104c1b08913045a37847c4877d0ef61c1c3ad8df30002021c8f9910323f137863e68a4e92270f7c9168d0d149d104e1c48f890efa1c1c78e8235245a41dc5274135871201c4489891113ce144c87789e309a240dc3be87830ef61c943d0875b1be63a34005800d085a37844f483c90f86485c6e682f9004a104c4ed84470269104e184841308463c12209c30908263c126f0c3df06e215943d7914b0b563eb42208de09b1f0f7c03881ab1b1e3f7472f8a5123e6340c7a74fdd9f123e063be87071f1d363e0388d8f1cbe27a26c7c07107be06ac4f184d106e20fdc3bd914b1366276a0d5c0711bd213cc28389e11f121df43838d071b1e08d401881ab010d363e0458ee5035530f60b68488936b01c40338a388f9b00c47be431d8a0a3f72033ceef00d60f7c18e87cd1ede3e0403390ef1885019e72f83df063a1f340148f6f00ce46f46224067863a1f34014806b007e01142138f890efa1dfc38387011bd60224033814b046a04646bf8bb6920f098487047cd920e397c3e68aca920f0c740358371120e43bc7c4877b0eb644245718ad522962a544d9c2612395241e18e806b06e2241c7c4877b158e2b341308239238e452c548490780d625244a6826104724382326c02923790c7618e8e5f0f9a30aa18ec06b00e22ae418e836104c208e48e38ce9187a00a403f8371010e1c143ad916722122eac2238c3286c30e2478e431d80d60c74616807f06e242248b384411f3e309c2238ba4863b01ac0388d19084e37a41e3854f0aaa241c13082390532470c1b0831d136626d4870431d82da01fc1b885a3220a1d6c8b3910f088210b42448483063a193426f8fed1b1e12fa882c0290e0a3e3261ecc3d186943be1c480711e39438601f816d1a32109c6f483c70a9e140428485551b6e0a64244831d0d3a431e06a80fea1131c147b68c268b230f240b6869f1a32109c6f4859120a70efc2444c3d9eda30f4382875b221140a67d690eea0231df47c44f43808a3c9e3ee87031d4101ae777806a9e4b062c05b4f0b88be062c7a147818f023d3a775c67708e9275e3499110889f13cc814406b889e275c0354ee788aa431a4ebc7cd1dd6275c11a8e671dcd3bae77489d793ae01147508a829dd300b48c74ee796fa397c5bf4ec988a645526ffc37f070a0ef46ff4dc9816e0a24058406b889e3b2455c802d22d201ac6e48e5f18553726900916916d601fc016804506e2309c6168f6d0aca1c1438491670fee1c043908441088e30a40328ba50316372406591ee9d93113c016916900d63b2464f8c2a9d933b2455c4edb9b6e0f1c26b84810dd2107c35786109d9301fc8b4802d008a0dc46168b6b046a02240aa87050e12459c3808721088201946e480cb019a3c2c5d24ead8aee39ea6f0c9e50d46276c1f8818b097d113e2278d2a88373b2420d4d2b80e22782227cc3b1a56113a6e8c3f11db534ae1ef8247006201c41fd877d0e0e345c043814b220627f2227c071089e27840388a4707be08d48e6908912533d3c520444f80e227841e38071148e01c45028071046a1594018807f08ce0f7c1b88d1702aa1c143838d2b0f7a3edc3be892d125219dc27b84fd0cb2085c81b90b50982113c8c98a189b77141c1bf4ca182f2378264fc2470a0e3baa64ec1731d5930ee0388a3893af1c0c7c449d188be062c09f49a5831643a23e6c02d0f9925de069913c9083111c0a68da48f9b07ec65047718cf6468a353c36b0dd9133611c9034876f144c0fd84fb0ee238fa035c04503f601ac6f940bd88b2059c829407180e202f435389c8817b3bbc038894d076e01c47e980bd099a486c4d044cd80623f4c84b82070efa25dc3838089045a08d488189a4817b13341db807105a60b5c02780bd1082327c13083c107e202bc3e68196908302f40278c9d00e2486c4e844cd891a0edc05e804f00e20b4c16b8c9f04c20f040578197099a1f36905922c899b013c05e83b7193a01c426687c586021f0a266c031237a275a1dbc9ad00e3013c11583b700e202f43538fa918250ede0388c3b1082133403886a7189e0edc3e288410d4e0e2426687cd00e200c45dc84cb029640123e2c0710f890ede1db8841908201c461dc6a7171b3bbc567484180e21a9c4208b81171a05548084b8d8d4e486c61d4841806201c4353884116ea425c3be87070112021c116823502962e348818b58908301c491787c58d4e30ba038c0710e57013c115c0391a5901c677780708403385401b807901e2404a038c201045613340388c0d040208ac038872b15591f0e11e91048e57080411587c30e5601c45ce879d8062081a395c201045601c460143b7806e013c3ce422b8402) (ReplayFast.packedGroup 6 0xaac11e8fa681fb262c0388ce9125608542338071059a0b0415682af01fa016c013803f024a17f43078291085607443c8837b138e039c4e141d183a227021bdc3c9074636ea10ac071059a0b0415682af01fa016c013803f024a0a4449281d185960b041548533042a07ec0e8837b10e107460fd81d110190a4608e896a83a321b443a81d110ee0a44434492581fa016c4db89c10f22271c0738c9f138503f607e8c3d124903f649d8999007e34b402080fd055a019c494895281fb0f5401f82a9055e00a47b78c3b01fa03fc08c81471cc530ee21389b69277266461d80451b1e3c9c49d4d8f9cce25aa695c3cd020133a6777898a987b0ab4494c2ab125124de0a590ed1bd52496038893700ce249261dc071125526d613583f30ae2174c2e3492984d6356247dc02f2009228626d884a8c9b0ab41578e1a839b117c6d741ab80aa08aa09ac0cd1c6503b60bc88a081cf019c073813501da073455683d900e219340d58a3502b23d3c3be877b208e1c1c50a89b5010d06ae03881ab1e391f9e11a8f5b1f1d0736076813500ce2ab4038864d12f228da076c7e71a561f9c07681cd026a23ec69b90370ef61dfc380892915962b1c223800b196924a63748a9091f7016c07380ed007e34b41f68fd3089d1f9e7ee8134833f3e041fd40ed839a039c09a8fdd00e203b426d8ac9033e01c407688fb10ca016c1f683a10a1e2b1c3f38a909007016c1f6880291f7067c43290370ef61e6c1ec842d1f4a2a420cfc0710b46219401f805b07da034c0138cdf0742067c0af82e91162108c76e888a833f051c01f807105d2108c671843b022a222c0cf819d117903b62d180ec9007466482a91328ac33e0481b41cd826a039c1d18d19039a158437488fa8fcf05341ec85650cca44943f38173034633fc6c2888b0516200a47dc05b1a6e0fb41ce850f07b2159481b87830f4211441268d8502e62a445638665829a448a2b0c0e7026a07341d18d190cca016c1f683a3073a143c8cc8d19007e40dc3c187a108a209346c2811509b610ec21183850a8224120e6c05b07da0e8c1ce85230a3a466468c803f1a5a3f4c03881cd086e10d447d8f810ac123ee7c083d91ede40dc10b84c1189217846c741cd839a016c1f683a3073a143c8cc8d19007e01c469390370efa1e0c38387a11bd611440a3824d05d23614211901e8017002c0088fb68ac30f6449441cd9f0201c40e644e989e638b42404135826a019c6014135826a30ea227c4271bd20f1c0b684531da63e6c24484e90d3903b601f805b07da109c6f4816d05d20e8466f80ec86c3034c182913c826b2ae40738c3d06c200a409a805b007e34b41f68fd30aca0e8c8cc839d086e148c3748ce9010e1c342dd88fb09c212ac25485e10f5a36146e4826705b219242b0844f0dc923ee01486e919d2021c38587970e1a16ec02d83ed07460e7428e8523233210d421b803f1a5a159447d85e10a8236941c284151bc208d48d98c269bc330dc7b18bae91f700a467480870e1a16ec7e98d8f1b4a22c442982350b1223d4147832511f5369661884d3184d363e1b586870d6d30f61b080e7005204d425883ed0746466421689b319d2021c382879b185246245d2413580b600fc69683ed1fa6159403884271bd20f1c09a84f31b1e114c7cd84e91da630f43df870f010e051c34e8488987b161c33b8c3c9b1f34641d18565191201fc5d58c390296113480d83e3010e005474146e98316471235bc6ed0dd2192435b82d89117222c67f40ed9c9e332c01382cf22ba3612073c0e701da019c556891316c925e67c0909681cf03b403880e712f227824dac009229525e603889131409219e3839010839b425c52140e781da039c0e688671505222e1468d8490cf219c44590370efa1c1c6f58147222e117c838488b89a22de2433c3d907f61df43839137210a37aa0e6c0e701da2a0c0e690370efa1c1c36fc0291f1907362658b7a81cf03b40e6891300e2049c07383d9023a2b2c1fd82f78efe1c04158c1fb00d9039e02d811d07da3f4c1d19199073a10dc21a85230a3a0ac40738149033e062c54842b189aa252456885e105ee1eb415841cd81da244c43280e702ae2b1c076811d00e225e4093891310ca039c0cf90370efe1c043bd83ed078e07347508f9b001600442208fb6833f33fc6c2828d0516219c0cf888a839b219481b877b0efe1c04750800b00223edc220811d00da07b407381470f0a1cd43be8d0700b60fb40b981b706b207341d0811508761024241848904c2137c33b86df22ae08b414c41cd8b460ec416a82cf0826065a073d0370efe1c043be806f1a0e00ac08e806d039a039a4bcc0ed1226047402d83ed0aca0e8c8cc839d0a1e219481b87e70efa1e0c0a381571a0e1e84228824d1b0a045421d840f08122b1c1e38489089e3fba432c4cb15911f9e81b87830f0a1cd43d081b31c1a1142332c4d109db132c56944b1936a30a2076c0ed15710ec6276852c81db03b41b0c565191230aa076c07114722dac0768ab885ef1eb42f08191096225e2076c0671806345c385873302aa04742d183ed00b637841f18361075a016c1f683a3073a147429191991fa6345c38587970e661c2439087010e0a32340aa84c1185210d407686c71b4a309c1e38453078a0bdc05b84bb04ce19ac35f42f782e6062c1d88ba481db)))) (q (q (ReplayFast.packedGroup 6 0x182c3038464822f18840138397022e10fa6d2c1691b4943861218f70a1bb06047f45089847e0892763cf211d8d41fe7908f76a0f30f6c6c88ed8a0e305a46ff506b87d23402832c57107de39ea826c57d12d5410e1e4909ca07f00fc78283829e3b00fc438486d9f6e21b2728c76f1f9123de83c89c091e3488c81b48ef808a3c7245dd07f0e1122de13b8c80916b118c2308dce893b1704665435586aa394224ac33d0cb5124624888ef116e127447b4491892a22d424888ba892b124c24a88f080f701541d280391c7601ec6718c7b2351378e01c8de2a0230dc402290dca00f090c0638cd29fe73acc7ab90969f5b03247cc4ca3805a328a4b6c3c912d93ea601c83a500aa01f26b7c1791f590c4e1e3831284df09bc6b74d1b87ce346a786c0d31e1933a61e88ce89da7116c7694e5d8e563ea2723c57d1c8d1c9e08a8e5c8de70544393447b81061bca0e4c033039111de23d847683bf3ae40ef4d478106351a7f6c3e3207d3c461e18f109f7f19ac1e2497592ea1c4a7c5c11d1c053c6e78d871b0e0a3e2a154c3d5055234ea7d9c3e50102323c3ae80111d653eb633784cb029204747614f3180aa3cc27d3c56507c616b27d2c37122cd34e60a983e702ea37dc3828f6b00020014719430787de34e20c6c18d060e43a27c6c273031614ba6bcd0c90a320ee46bc4f8183ea1f7427d921f22dd36463be8d910ef535ae0168d6a9ed300f44384f638e0e4582796c3fb0e063a8a134c3a304d10a6e6a1805704d6175c88c829a88d31df423490369cf3350c02d8e789e4f1e4400d88709e3b0f547b44f178c161432787c23103a934267728d091a753c262e187591b593b760a384749dab15947d94ea584a634ca741ccc9215a3812731c3e71e2d39367df8e4c9cbb12ac7264e478472391a716c5130aca0f7c2d6460f9cba3a52166c2cd0c1e10ea70dd0650145380e0ab8eba8b7f16fc0f383b09bff08fc25e436188c60d826f1d0c9074a01542758c3a9bc3034c7534cf182aa33c468b43138072109c18990c29b93130c22190068aff00e467a83810c5215fa6e3c3ef0b9a171c35985ea9b7715d41e08055213a25b46d9c40907352a16542859e9b5f092c7974da580763a626c8c725191e34826c7cf5d1f3535c61f48d6380aa0e7463d807a8aff15fc2864cd982de336266bc16919ad086e10d80b49ac3062c25d4d5187de3fca67dcd9112d533a61258cbf8d2a3f7a61ec23320ee1c3438585bb0f2e38641da91969877432470f909c96ab12bc2e44a859e4239ea4e5c1531bd519fe3f5867e938700a4046452f809e43aa277c1e509de14ba4e0c1751e3d267e045870d0e1616ec3cb8e030b190c4e0b680d306263b52311c6231e11266626489828217042408580b0898b131462484c31861131626284c9184d260e6288c29099e31024bfc2731bc525f63be89758e0e3a524b6cf05219112d622984b519f61daa4b5c3c71f21254e0598353016124ee49d8ad502aa2e0a49dc15702b22a12497c3cd0d263f7a208c153010d04461ea8f6e81b7104408880da8d6b00c435a492b806208d464483af0fc924a602d83ed073924961f78d74855f07cc66342ad855a0abc83549158ae20f347c84871879221c243ac0311e7d21c628383a3070506b6126917881530b244e14095812a21c474a87070efa1f7443a81ad0152025413d891501923e644cc49158e5606b243ac1ad0e560254438824d198e07cc49542ab855a0aac73e41ad92b606b41268095055a0aac1298d59138d06b6438809504f60744116895b07b606b46b080a50e1a1c1c3a6877d0506069c1fe41ad8e261c6464787070e9a1dec0458283035a0ff2438c0a91291165e1f9859719011cbe6a890d88b2f358c05a432b875a3d3a165c3c90a0e165a160c22d05810b2612082c1855a0aac7d340a9812a09ec10a823f0152013c0e8c2cb05920ab41558223045215f413c40fd805607fc82640a9842a0ab41558cd3044602a40634095931603f40e88094842b00f46964095812a256a0d5c0290fc902561ed8095042a05d40a581ab045a0ab41558031010e1c148e882228357085404a814b02ea022c3828c8f1e3e0b040d58998858308540ba80950296410c495422b805236ca10ac09504560b04025897d07b60a440a3808b0e0a1c1c647877d042a0282160c22b009602541ed82ad055608b411a89830522051c1118031049a32fc04341a187b600a48e091cf07f206846f5422b92fa08ac04a8291028e0cac3828707191e1df449583db0086410c10aceb302e60b047a782148657051c68b8deb02be2452115c09504561c141958291028e2d52195cf8f13050b0615582af230108ae64783db05560abc11580a11d6605cc0d582c08457010411542c192ea35c44cf428b848a12f204ac949012a25f40b18290812b0a2c4a4817507b6025406682c120621ca43c042c18dfe3bcc497409582ea0f6c15682af058202fc01a802700820284647877b1db202544b642c1858225b47ac8914858305d41ed803b065624bc268814d088e0b043978793036611bc08c841523050cae7ac89b68553323c3bd8f4e8517252415682ab0552371c0b7824506560a2c111486d8ef640da2fec2ad055647220e8c1d113150b066478c8d1a410a4616482cd05560abc09e8f2d2201085615582af12fe35c44e541d1855a) (q (ReplayFast.packedGroup 6 0x7ec5f552478682370a7fcc1f303f62fea1c7cff9071d0a0e2b282830b11423e0ac923c9f8f1a047e3908ea2f305a4579471b80961c6a31cc11d16fd18de0b18e98822718dc31c86e48167044c059515581ba0782378c14b0de13e8e2bb8fa2a107091c841501f8c72455272ec0551cb92666363899899b30f3c66c4f5f87923d7a64bc40f203d017e1f5805e8bfb17f48bc46b7992e1ada227c3e9089d46de1f591b6819f0a9c0674dbb877a36ea25ac4d70969432e01590caa48b0f6410b47af86e21eba921c031245949062a285c6a47f09042cf523d82fe3aba91dceb5034a38e2903c2bf0a2d1bc6009800f191a323c3784d7b87e235ea763c3c91d8d12c669384b0a3bf01548ef4d6987de35a22bfc3bd0afd47a622c8d2a9b2f114c212841f1b2d3e8e18082411f451bc60ba86f0a3730f5c8dc41e783ce33342e14aed95da442457b519da0ca0f241c1516587e609cc02c4cc384660cec12980011985449e6488d169c330e8c71340d79a0e35b4267867b233a3862024c04922ad014602880d69ac3117c1f88d609fc32fac3b6cb2f00e229123a8cbed0dbb2cc433fc071148d0d1e1a48347016916f608a920688d71d4c3ec901481cb11ac07245b38ece19fa2cac453090d12ce7f0808a852b3ae41d0405980b202da0a1c751211d024e11f82950dba024c062923d0b7a165a049c6dd06960a541b782c70966050c8f484af0b66024c062414386961b7414a830b063e0dbc16384b302861b0425785b30966029c1a586dd052a0c2c3b6836f0b7a024c2ca85eb0192449c17583a900f9050e2de866d0d72050a259c34b0dba12cc35f4143832e050c335c0251ab112ce335866d052a1b748b284b3247548f612085e6a4770f142ca85e683cf170c0f385c89b2f3bf46cb503f879240fa91cc3c9070148de1ed8d9107f9408633d84cf204148d62b885cf0b8548ce1398596a4630f2c05c8cd6a2c3133c8b08e2aa45f0c74658522d87b63442810d021243d48a6484890b0dae23fa326c3c7213a107c21290c900aa0e9401c83bf08ae0e6432684eb0c2148962db86e6a44708cc3f2521f9a1e409a90dc97d07f948668788486a23f36dc88f43998c7a18ec1cc4ee79dce43c290ac2410aee32cc18e91d8a417094c1575209878e115422b8dcf06fe10941df83c31b6e14742788023073948062e98f92a3f736dc20f85791f3541ee34f907a9fbf1a541208fdea0cb3c848324e9d888619ec74e51f5837e09b485051f383e600b4388506987a200ec0ae906923a2031a145c1630515407e256901ea3df0e8c20f8feea3d30d240cd45b18d4a372c2d883b50a1e127c21691a8a1e70c548794ed987b63b627bccd6d0ebe3de423851d1849234728e7c3cb1bc547361198ee50f6a1efc647870f194e00048134f118e0e3c428e4cd0f1f1d47061e38de2a37b1594644407b807201ea833c23103e6419a7abcf1f1eae1f728dac57707a20f12796c301045207044bb452992a6065a02fc05f0a520e726c9cd9307ed399612190a088ff0fcc23f4d75881610aa38fc3d104864402388c0431f861c44653428384a61ed43df85bb00921ec43a787831a360a0c369903683e307c400382db050d04a608381288207413c7ca83fb1e5a07bc0fb877b191e02841a081031b8511fe23e847908fe1c7a14dc3f305351fae2b885d322291e1e0188e651d5111de21284768227044c0584757879225b4211909c8df30f2401f913b1da63b1a30dc3ef0ba235d220ec08123690396072841c835306a443b40f3881203ca20ec61b056a1d5c37c87870fd610742f68680813705bc04d51998cee1e628c9c1fb20751de62b283e70ef1464628784509e8313cc7724ccf999e354a3f9c4f31e81126e26390d48677094c1f38e1a80930f642b287b50f6246543df874f191e094c68d8ca7014a0a0c16f833b0016126c024865d0fe546261ec8565232a323c1298d1b194e029414182df0caa0cec005849b00921fca8c1c095135146067d28704a2f30aac0e85167885640328b0c7b707f9448e3c8801b0746389c1de857b07020e0c2048dce9d8f142c763485590aa215c3648858a0f7448c83d41e1a22e07828aac66d195544fe570823318e5180e301842a9e5b0f6c7964e6b845e08c456b497792ee0d84735513d806a3cba3e4c7c9029a2ed24eec9dd03f62a9a0f0ca8303c22b1a89dc3c9070d02be02780ae9c0b0f24702513788b21202829c3b920a544ce1dc83bb0975260e2628982a2470ef48f4511987720e7272ed1a907360fac66f48a98c6e18e437148a78d92239229ac8a90a6a229a09ed1f5027935c66198ad5149e068459b476f817239721c6c7dd0ede0e3203dcd7100f5444601491c0a19b15f46e34f1187b643320c6c437031a3cc26c5cd8b1e213d968ae8ea69e370f9478d4e5182fe3d926f9c04b1ca237ca648cc911d65443e00f8e28a20b0f6c0ba8ed98142323c3bd8ed8a20708c46985101806a02e404c50ef82fe398a875c4ef044943a667585c4a117098c6d0507d8cd61af20ecc5db03b13d6e0a38e9899630fcc6584f4589a23d147a746839eb6022a282d07d21162bf227fc577044d07660ec8e8b0d1e14142cc41d98b36167428284ff0d05074e0168064800f076400381d299c333845fa81f3149d33860fa81fb1455181e5e3817f160510fe2fb8ce0872f) (ReplayFast.packedGroup 6 0x3a7c77e83c50816407c6e785cd139e2604126835f02ea1d222b5c3ef1aca3bf465b432b8baa249205dc06901762cdc0fbc0b924a502ee1e5902d07522cac05c8d830aa22132034c1f70ad601a404f804b033a44143b08a1e80d313441ea837100d2297c4fc83fd0efa1dec6b990710e4a287c505914b088e37d47188c0914c101a626880451fae1c0c016877f11de1c0408e8069249241c46698af301762d7a0fbc56b0656027c0ce81f70ec30a2c0b180c71c2907de0259105143106767eb877b191e324c3ad90c503ba18cc1ea8eb70efe1c043be8d6d1ea605ec0be804b1fe602042688371005a3f0c75182a503ee0674762432b8ad61d843c7832b07aa0dc48928d7314310cae19589f31dde28a2195c27b06561ea6063925286570f5426883fd0efa29246b6823106560f2c1f990710f52055c2be82731aca11042378a4b082a1754806924120251ea61188a110baa1f0411f86b309b623d23c7c56b148e1d860228fd70efe1c04750876120e23bbc57747619fae1dfc38080450e063a848388b5a8bdf1054896456b8ad6290462285178fba012c7f9802d01020f541b8877b0efe323c3ad82a50e02324c82b9039218a3adc7e1863303ba07dc3b087a90f1e10c42f784051f4a145a2b5c56b14823d246518be68ad73bbc595411b8ad6046c7488d87159507be18a829882372bc42b5811b1596397c2b5411b83de046c52241ef84920f542ee803d0a0e12f489d811f8b32051c20a89348237092479184d107aa0dc40228fd7005a23bc3be877b0efe047408f811b1ada323c3ad8701218a3adc034863303de12f40a39179010240e47f982a51d892bc62b58e5f188522861f78667149d02661e882490176026473c456d93ea42c4578456b8ad615b4450927523e522864508e91006a0f44268824b1d3244040b18b2f246e2ed2450c4d10c5a0eac63f90131142142c2058da5085515b62b58ac70c5a310a2b5c56d0ad6497493ace91159549762b691f395421c0c4f0456b8ad63a4462a8beb05521c7c597456ba3e615ac5f551f387aa3d3c3be8d6d09a2141c8bbc57724b915b6563856d1d22310a2b6c0950ada141c8bb4cad87a215dc656517787a22f9c5208ca30e021dfc2bb824322f6166c2ed8c4891430f442b88cb1078a031c1f788a09e8b450c16c812322ed32ae64791d698bf007c542c2730449293e1f78fc519560f1249ac6771e8924ce08e88ee8ad713441ea8371007a1c0c5308933126a40dc3be8d6d0e4a3a640a38da5141635cc50f84470ad638e224ac41708323b3424a47039fae1c0c651456d87a2293c63489cd17ea328c8f98701166e1dfc2bb824307fe45ec2658c6b18be1a541f88a848ad73cec89681771bea11c42b5856d082e1064766865aa4e7031c3b446579ada05342238f3b0cae11c279dc0831e75447e1f78efc88ef307c1c085090a02107c23f8477223d1a2e2e9868aa4e308d4642522f922a137a75ecebd097d3e4e11e892e8d17091c3458f92a3e3133c8024f3f8cce1192705ce4119ed11a62b2807f006208d47c78d2f0e0a1c1c2348fa4841b00c479f420583da081410682811b72382a8d9c77b2079411617f8271044d1ede8d987b7208933de1208fdf0ae20fcc658827319ee36848508303038213bc30885cd08b636b27edc4af1b59355622f91f11aa917e62e78571079a32c4917831d0bf2146c7ed84f0860f0934183526f8bb23542035c06b1f1149b62128509201945ae3ee84fb22d537b601a90748adf094c7ca44e586e2111c041877d0ef61c943af875b1bea38e4245833d0cc213946f6856e8de700cc37947d18fa21dea935cd6d20ca3baa6cac4f3205902be01e907480f3013c03c82f11b2a041c10c80aea4d3110c2618470a4cf07d471150a78ef61d6c853429b807a091204cd0b300360fcc05d85d7053602641de8fc4848b091479750a7a18a143c853526583f6412a931c03d1b5d49861d59012a4bf05ac77a447b819a11ea02cced700b13dce2298f729e7f08bc79f525d84863bae806841507a212f42cf81471dd5493e1e48e4b240209ac1f989b5196241943338ccd1e0a0b5416282cf08c2493a92dc7032079356e33d84cf1ab60ff2917c57107e60f3491786988207010c1ed802d020520661e58fe51aca115c22a8db71b9e1094806462d84863d7a2e0c0c110310d56069803f004d0b9e2e08354854b0a9415386ee857718b417382ba83c7078c2a38ccca3db13042c180a90bbe1a4c281850b11520f346db84811eba47b2710ce2119e915ce2b98e7aa4b310241e48383007e10aa6cfc6291b3d495e22387e0a4a708fc669432b8cf6494c20a832b0b160ebc1da925587fa36366c6846c86571eec2dd87970f060cac2365253a01a13cc8b5917a9f7f034c01d813f1e1a066c6ea8e369e8f012c1f08e33000a3ac23f6cf4724891fa61a8891519d507a60f281e9004d1f8e3f487e303321fb432182bd0d5136b66d68fbf0d8149361e383f11b2d488627d92210fb90e3e1ea838ea4934934924925183ea2912927c19700b1395e0a58e57138134160a58d04a49b49349274dc387c2415c78f8c9302fa370a927c23917bd489691286eca49b090411c8bed249e24ac926524f847e08e455052479eae0e347c28105248d464602d8f9907da09348c883a0a49b08e45f5524b874a3ffa924c23903e6))) (q (q (ReplayFast.packedGroup 6 0x7dc574417d87120f547a7877d1ada13448968415010a01a480684f307960f547a7877d0f061bd43a6873720e211ac116910115dd05ee1ea8f4f0efe1c04838817b1d5227fa0bdd07102f61c0c4fe417b87aa3d3c3be8d6d09a241c48968415201a13cc0bd83d51e9e1e0c37a874d0efa1cdc381846b046228320bdd07107aa3d3c3c186f50efa35b4268912d082a403427989170efe1c040be817a922f07d48b7417d87aa3d3c3be8d6d09a244b420a900d0a160f2c838853307121c0c48b8cf7141d05ee65189ec828741c404283d50712012c04a806909a23d3c7f990791db23dfc3be877b12ca258c5a48b5916a605f40bd8d6d191e1d6c1e583ef1926122c0ee81430afa359411f8b571e423baa0a1c231028535ae18c90f29a9b02e43b44d09a0e22de265bca1d1b0e2f1a0a1c3d507f61e0c37a874d0efa1cdc0a14c09830228625e5c4fb08d707d4003853f050e185c16e82b506be11aa5ddd12d082a49825c9c1751ead2d760ba81fb1fd1050e27d814322d50b8e30390cd179d050e0fa8287000e14fc17182a1028505a60b483cb00763bd25a1c0850f170e2403444019e9e1dec6478ed91f2a3fcc82b817d080209643a3878a81af341c7158e1d01ad2bce22e83c495e30fc47924a4f94363d0c5a84a1f9e862d72508c5990d1e3a22477c2d705a6064c6a644a582e61a8c252478f88a611de1f98d6480d31e3c0348aca838b128c2b1914c80d301a43c781c508ee29c4025904d1fe62b2223bc09507e625341e387af159223bc4f08039075211da477c4cb07aa0dc4857802d11de425c5508119023a1dec541803f1a32109c6f48d7f0a8a2a448858d488f5f0fcc38cc3c71a0117e61f985710b9e3f142fc41c58f1e01a438c8acf0f5e145c565804b1fe6119c0e28095129a2b244f08aa1078e00e41d4902d070213cc2808509083e373c6c48a1109aa2b442f0868506d63b6a508d03711e21dec1168c8f19260c0c78a47af959e2b2c04a83c71422132c4a68a711592039c55090af0f5e2782508c3c714e2039c5508231215e23c46ca89e08e331e3c566878f159e1c645658a111cbe2a82508cd3b0e2a1c046518a1e930311644c0471980d21e3c38c8acd0f1e28445384a1fa4ea2782508c78f159e019c5508ac924ea132c4f080450175282e2798990939f13542658ae0932315dc12091d89303059c7d147afa49a00e41d483808e332b346e88a708c630eac68c8b7c8b5f15c472c44078172347a153ca0b0cde287a0e7c57d1f2107162b2804b01020dc411882531a760cec68485af0e261c640e784f709fa07143188d070f5e1d3400c91570cba4364153840691730f3c92f478f815e01a2154c0351b5d081668c8f6107550626524806713e5046e1e7845307e20f1205dd0611ad501a608d80690312081405d819d0096441404a8a91055222e43c78aca8553012c268910505522a423c7c4d107aa0ff43bd8301191e324c137824d07761e3c81648b99fe62792154c45f07aa0aa41fe46e1860209ba154c77b0602323c13740bb831202ec0258205220a1344040811b00d20aa456790370efa1dec3d78c8f08823c7c6498173049a19ae2b58a9085532b3c1548aa08ad708e4180904884df3c7c6498173049a19ac0a24189823601a4565811b00d229c42b5811b00d201c4550856b009e0ea410284d10176046c03483d5012a0ff43c2873511721b848a88da902e6061c0c48d770d2209bc08c8db903661f4c49ac15715051b8626883d507fa1df46b683a90dc208c456788f109e633d428c83bb082a2b2472281571f3e2a0a370c4d107fa1e0c3d0874d075202541f8845f031614bc6a6824d0462071c56784511b8a23c428786a309e6156c6b084e10dc2157245cc4d107aa0ff43c28735012a24d44c08a9111722b224c0c04f1b5205cc139915107e60ea40c781911aee1a44137811900b206cc3e981e0926b0f541b88acf224a2a422b5c11b00d229c4102811b00d215ac8f989e107e6429c7eb456ba3e6019c5674205823601a456341c7809e081205dc11b159a01a603480bb038e15ac6b99079079624d47788b96926b012c26883d504f60aa41fe8bcb1fe61dec2be8bc5191e08fc649824d21d6371a2b5c069017615ac0e38d730752404c1e5902d09e641e47798b91082a13441ea83fd04621df48558925828e37fa0e3c56b017601a40e383cb047e440459741c789a2071c6b983a9202610541e5902d09e60f544928ef31619249626883fd04621df46b690ab225a055c8388ae891730dc41ea84d107fa1df422187850e6a1dec3cd8725029a452c0bc9107225242ea2b5c0bb00d215ac62983a91ae613448098415176e270477f912c8f1f3f5445a456b817601a42b581f716851d2611f91008ad7134459881c7875200d405c804f0402212c26d921d05e103ae21183611b9d02ce02780b2817701a405d8c430096025462283cb075240b480984f30a0214247788749132203ac2b58ff317e503ae809841501d62fe48af88f081d708b425e8d7320e2051c5c98b5d138200cc71780cd0e26071c03780ea8e930f2c81685090a0213cc1d49013009602541188ff31a12311c3a4878f1ae6027c0ca8bbb02ea08fc45c478f8afa0fbc77e8a4e8e93012c7f983cb07aa17543a490ff07fa1dec64789c11ae62eea3a4c5410baa15f4284850107de) (ReplayFast.packedGroup 6 0xf541b882331d2a00c43868705243e1d3439d8c8f0eb60a940518f1f049e094424983930c6607c40bd432b991e09ba115c463065614c4115822d1ebe2fb2298c235045708ac514432b88c6060c1958e950e0a323c78f857d02e625ac5218d3d1811118e06f8aa101be42bc4f0418388c6310c231878b03062f9c7488c4500960f542988e9500621c1490f8c8f0eb626dc4dc8c4101463c7c12681730b363512298c3d5009615f474a80310e0a487c647875b098a028c78f8e610baa09342498bb10726143c2e383bf0dc1118e2318beb08c61e2c0c185311d222fb44c5804b07aa3e3c3828707191e1d6c3be80a31e3e09340b9898f17d215b42cdc3ef0baa1acc3ea85c5067a143c70784be8adb3dec5f8453188c61e2c0c184c31d222fb4235c031046a48b2231c78b08d6118c1ea804b1d2a1c1464780a3049a145c2988c531896315c2b3c5710c3514c61ea80312445118e235878b03063a442318531049a183a298c517189a35a462d4517845e00c424ac4cf2459118e1ea90bc84df118c137446b8f16130c20cc031045e48b220bc0df15410cf61dd845b1b9e40b20c1c18314520cf41c5c97d1f910cf619e81838f16060c088832b17ee2fd47af822d04550cae01483d520961f743f2877b04fa3eea0c1c51701be2784514804b07aa3e3c0188705243e323c051824d148a29042be90210986292c1958a4282f71d6c0258371091e124c0c1841d02f60e4a19ec0df13c10bf611a822a8567443c77a409b818e026a150ce9118890a3622184c320b240f20eac4fb09a21f743c186f50e9a1df439b8d0703aa08c40fa8e2b02ae45ac6429221050e001c29f90ab0cfa19e42b3863306ba0a8420b86fb0c8509be184826e81bf35cc05780de83ab0f541fd87830dea1d343be873704622f2a07ec5711b5e092c62f40df81be2ec407e83cb0e922e4c06f8b2a833b166c0a1c59f0d2a17a207ec0df20e203f43ee877b0efe323c38081431dde15b44e08a4e8287287c51540fd810a0e2403480df20e203f40a18a4e82a30fcc6c04143a0e21f743bd8c8f13821dfc380856d0efa1cdc683827b0a6633840a18f43046213ec7c08033190a08fc0ea8a530ac606ec54241439e9a281a07ec085071201a406f907101fa2d445df8a1b008a3c0c7508bc10e021dfc8bd8ce9178503f6042838900d214cc13d80df19c2084c04183cb047e334c0638d09006603340a180fd1e06144c52891f50a620eac46d40fd81fa294a0a1c38904e615f41f98a85208a0f140dd802309de40446d485c70b9a29442e88fda81bf41c4042838901be050c0348ef31dde067414683d51e9e1dec3ad8c8f0efa1cdc13d907102a20b8c48c891b13de41742458a230a2a38a46e181bb03f20acc01984fb03ad0a365ab82e31441067606f83d507123d3c3be8d6d010a01a429984d11de62eea0a1c0df20e202141ea83891b0e09240a18f2300d23d3c3bd875b033a0b8c0a8419d84923c8c2c180a91b0e0f444f7891d00963fcc82e8cb7144605f68328e4a82a327f40ce8ae88287037c1248d8707a241c404283d506e20e2404184471e46334c25e8069028e13447a790790efa1dec3928f790eb6174c14681431bea0be427f414395da27b206fcb430a66037c0a883cb02861f747a6877b14261d6c11f910115f2012c7f98f95091641745ca824d0a1e43345cc41438286037c0a8803312e2262c5a183d50aee090c7a58a130e3e2be40258ff309a23d3c7bf8b950efa49ac5cc415181be050c0be83d505fa054422383d506e213447a782e30efa247c4908a2f1ada1c9479d912d08e238e46fa85670ad212520bec3d50286037c5a1817d05fb3d3c83c877d0e4a38e43378173161a357c5f442e380561344499417d87a2262c1ea837109a23d3c83c877d0efe35b43928f3b0e0244b433785631d521054516892308d627c206fcb430286037c0be82fd07961f743c1874d0efa1cdc68381f509a2055c171833d1f0208c427d916b0cfa321491090ab050e0a0400386790ace18cc28a841706720a8412d87470eed0cf63a48b0285c7055c26880330fba1dec3ad877d0a660dc404f8081009632a476c838d1f0a122c7f982a50c6a0934287851105c608c427d916b0cfa42ac33c84170f190bf63ee877d0e4a38e46fa833d06e20f5479d866102a20a8c3bd875b1ada1344896866f082e106417e87650ece1e2480b838b0c6614442f9417d81fa1f743c1874d0efa1cdc683817d144208c427d803303ea321414081d50ac609340dd908882fb1f743be87251c7237d419e837107aa3cec330815105461e0c37a8d6d03ea13448968415082e106480684f30a7e14f431785111bdd037e5a181430cae05f42c180a907a21f743c287350f061bd43be8d6d03ea13440ab824b220245dc279916f01be255c5828ce920ca2c1c58085052251037e0fa80330fba1e1439a877d0e6e0dc4040804b1f0a093473281bb03aa075c00c827f01be06e232bc58301520f4407e87dd0f061bd43be8d6d0a660e2401e817d123a07d41258769018e13442bb91771c8213cc67b916f144511ae80683f11e420f120bec7dd0efa1c940a882a306e20f542c187830dea35b40fa84d1225a105420b8419201a13cc8b7853f0a7a18bc288865682f7159c9034143a0e202141c48143012a01a40bd817d03ee2baa0bed07102fa)) (q (ReplayFast.packedGroup 6 0x1c42be8a7112d63e141c68f5709162b2421781850932144428a841d04b2491c2b4874703f21ddc320853e80171f743c186f50f421df4683877b09f60f5428985651efe468c29c82650b56002c309865d0d921f8c34042658fba1dec3ad87830f420f5428985651efe3a342d5849700150886067806901be2b3455081f50fba13ec118916b0efa1e0c68387370e9a1bd42c48007050e14fc2b4861705b61b5c3d941dd879a15c42e98263047a09948509201125e189427781c103b9067e1e48ca483132694110852e819f01a493283d500623df4034892b015214cc1c482a50792033c0c482bd0ae2067c01c8875045a392c72085032402174c2b88fdf054236fa15ec2bd1be6311a15ec36d1655062606783d504a22f9a067c2a500d20af43f581891be60f5412880ce82271a7c1e485df06d6420c83d81131eb90626018892b015206241b280711f1225743be89810b221c1c842808686cb29240388b32857b0a94034892b01520f5412880310fba1df4383808702aa263c2c88b5a854b01a44958c45054a0f54034825100621f743f2877d045a1c1c04382bd0b46033c49580a90a660e241b283ab1a32391c9074365828e01c44b08dbf211605540e081bf06060bfc57a8e071e890af603487dd12560f543bd875b04a21d4482e8c58854b0f54034825112562fb2150c4ef03bb098c84588a121d1067e49580a90a660e24528893104c608f41e485d31cde480472584ef20ca17148ee866282f7174c131823d1cde13bc65e85c523ba0fbc33190de82230d5c45b40cf80963fcc018892b00fe0f541b887dd1f0a0e341c7877b03ba18d42888c8f054a370c82b82bd04b21d143a18789086217b420287730eb901a61c4806902f6037c1ea8031019e067c150822d046a044404f804b1d620d940ac8f6b1d5e1c140b9817f191e324c1268bb508d2312a1b2d183139a35c46338bbd00720f2472385771c8231a48418f2d18d624ec3f6411184f604448c18389139a2cdc6338067249e31a2150c3d51a1a033c0cf8c42822304447f0419f819e00c40bd83d5033e3df401881a1091e08d41508364891f06848c1804b07aa0224520870d0e0a1c1c4dc8e9104160ea42dd87a1191e1d6c3be8c4519263c7c8eb8217049a05cc6208c490bc2166c6238ee5206e159427984c1205a156c6f8913288d3117c2b54463a17e171a104c45f23a9067e067817b041204440cf841b9cbe3112104c20906da106c72f867e883701c41ea8f8f08d21c1c3be8a490bae085c81e8a4b1aa2290a1b6c07114810d9672f8a508413082472f8b3084132cac1ea8f8f04121c1c2eb877d042e40f459a8d51165908262348b3284070fc4101820900b1033e01880cf06ca3ac4231898117690d96067838902f61db40318e670c61033e018817b019e08d41b281a11cbe3ac402583d5148e2edc6cc8d3d16fe05cc0aa8eae86cb05ec0678235045a02541b28f5f0dba399c4e28b31120e2dfa1b2c17b019e08d472f853100ce3162137c0630ea1033e0bd8e5f00620224383877d0e0a323c04a83d5091e06848eb8f1f02e6033c1378a430ed6085c525426f8bae324c12683c7041600e41d48c1f0702157c284841f1b9e15e413783ef0d721722137d1d700623ac41378bb2819f00c40448705191e3c7c0b991d71d62068402583c70e0e1df438685bb07aa0dc41c48365149224b45238a19206e339426080cf14090d961d48c1f09e6106c249836506da31649228c5a86db085c7728c5c86cb0ea460f8039078e0e0420f8dcf0a02142410585e109ae1a143578edb09720db41b28ce71f71124e6268ee5189d123e1e3803107120224383877d0e0a1d6c646809507aa124c25a848f09d240ac75b8d110a1e10b426a90a5165a3dcc59a44e993e61e3c521448f8062123a25ac3c700e200e46cc83a9183e25741c08aef0a12140410b841f1b6e2cd46e78579096a1a143568675165a19bc1848afc89270f1c01880890e0e1df438685bb07aa425c24981891cce344426084f708a614c403383f118b22e047cd84271bd2158c2744531966213f67ee8b3289ef3134252cfdd189d124e13d806300e20ea460f87511e822cca247d0ed0111118e43a823518a5106e4e28ee51391033e01880890e0e1df4384872100fe1c14152870d0b761c3c233877922ae40dc2208677091e121c0a380ce88073f7452443938d463caa106c241107905ee06f820d154208340bd8bef080608341c94403841a3f745f68beb0393141c4c840cf9f6e3b948ab865909ee13f420180cf0391100e201841a82f71e2c106817b17d60e4c0f8819f17d90e4e01883d517ce457c195c1592009067e1ea819e82f708340bd8b0c841b08343c54251845e489a127c03907524544115c3c707e60e041c184250a0247ea0f8c583015217e20e7c7c1094a36a20c1c7050f3633420bdc18302f608ac5f583c703e2073c625422b82f6037c565417b830608ac0bd878a83e33a54655870482f70f1c748803907523664816838102f6107c0f883c7039e31320f8c0a917da27145bf8e95045e373c3ef870506562eda0bdc3a9078e00e41c0841f205a36640bd81f1039e2fa20f8c3a9078e00e41c0841f205a02540e78e9500621c147588c8f137e2ecc1378dce82f705ec4c5898f16b6373c7c782350fbe1c141958b9082f713cc02580810b46) (ReplayFast.packedGroup 6 0x125e48a8c0c89271324606448f80be122e671846d9f520844163843a87270184601438f80c22ab2197c3a51c7637ec02f8c9a85530f5c1ed8b1c83e307d44f341ad860a0cba04dc3cd08b232c2030c09b0ae2174c88a8061048e3d7a026c5711a3e0904026409b8136122c6d281ad071d03f688f8cf31c91026e04d81ad001607c454f80fd161507c60d6809b03e20aa400580fd164d0aa61e6800b0ae229bc4ef8945005a17e47c88abf157a366c1ee86fd0eb640ac28783f30ae209cc2e685c70ba21fa481983570fdd026e04f81ad03e2026c1c741f1835a0aa41c741ad892e07c40d6800b164e012c24789751d6507c61c48493072607c42364497892624541c9449380162f7c0058e950e121c0451c81f31b7906163cd81848917002c613800b17be0e4c218848b1f421c24380800b194628e2245c38f0c5a01820dac35f09a606d223dc0350c6d0e4e7488060830b0fcc0b980ab0726128a030c0610016309a09ac02f02aa39547594061830a11ec03081ad0ba604d401884931ed504d61e48eab08f6018402583e1091e00c4847406180c2460c23d800b071204d424585d3096612d424b84b90096002c75987150e023aa46d289de89730f840058a3b175200b45ae44b587923734281803f0ae20fbc7e281e70d72381c1d592388967027c00584b320d22afa259c3c91d56002c04f906913be12d455e448b8712018409a83c91b9a06148c1847b0016261c513838d005a3f0c83286fd17c60dc664790b6826b002c245837080c3061423d8061035a174c09a91170062021c249c705191e15c424983ef1d0904d623d80610792012c1f0800b1d5604d489383c91d56123e0058c28826b47fc5b78031247901860c29183079211ec025800b00c22f944d88b71157e361c1248a3d1c9604748328e03187101868c1847b06e2123c1e4804b07c2002c2598135049201847254135950204d4547406180960f84005838900c200cc09a8a1712f604748328e511751018604f8969150212e401e806089670f24025800b1d560a2c25944b994062dbc25ac02d232512ce54089df1f162af224cc3ef0b8e13bc74344979b4a2afa249c04b00163acc4e08ba8891f002c245cd8715710d7611e835c88f7460c005838906e2091c1ae8b2686e306140d6c00b17bd06160058c27001630ac0d68da5035a061401e86370ae2090c02583e100160dc421886f3174910c60058b6a835b061404f827b00160e240d683ab086106b60c2838f007211ec24581f51d2a1c146478c93049a06b41e4857100160e241208fdf238e390411284ff0c9606ec27781c10606321c279913b1ad6381c29a815312f5122e23d8039030a0e3c1e4857100160e241208fdf1c82192c0fa8e950e0a323c649824d044a13fc81a81bb09de321c2798d6b0a6a056c0a98b4c88f708bc1c74431818610c2236c72b019d0f560ac90770e1a1c2c3a6873306be35f20c2c00b1856002c59391830b060f541c48185019f00e406741858482002c1c49183045e11b42b8818488db36c4493443184260e34419441d883a1c32030c06120c910be1cb83c4882f034c01343d587aa002c59344019e0e0f121eac3d5082e100220ec74d2235105e0059071158110061ea800b15822dcc61a85a1001628fc015804507960fcc1b88157047e15f41398d731aca2eb4220847a871b0e342008a3c880b457401343d587aa0e3a200c38d03ea289a1eac38904960d021c7c00b15710e360f981fb17c90db60f989dc86bb26d431d924e830b2a1400f818486830f44658857107e609cc2fe9151150a33dc81a802309de17ec2fb84651b5212bc2e642bd8172334a152c23309650a860ac8155170909967ba85c884b30d84703425782aa23ea0fec3ab019221320eac6b90bfd07160fe835d050d06761e685d10b5d06662ba8af280d3132c3cd844d02f20714886400b80d23d3400540df875620ca067d1510309002e06780df00162782026c0231509002e0ea800b033215c41e48069009a06740258f7f0b0602a406780df07aa1f747c2838f049a143c4a68ac907de3aac2e68a910d7241942728ff51d26381c54141d5833a012c7f9419980d206640cec00b019e01a406f8389033a00e42c180a90a6625340c28a70833b002c06780690a66037c1e48a71159e01c47c48aa10f0607d437a916f0aee13cc120819c809b033c06f89e1009a002c0ea804b019e037c7f98ac703f3245456441d580d201340ccc04b019e037c7bf8ace830b0f242b882411c150416279913a809b033c06f8257001601342b885830152033c06f8a7107e62534563896b1cf61644564845915063f8c548404d8016033c03480df0fba1e0c37a8acf154207d48b784f313222b1a005c00b01be033c566400b80d2002c0c2826500963e540ea84fb0fba1df4026877b0eb6122c28a8f57068209643a2878903320e3408286350102323c3c186f50e6e35b41ea837109a2475c20084310be21114923875f08da07e433d85850a7e40540034265819e037c4f0825780e229c2110c9eb00e229ea026c7dd0ef61d6c3c187a10efa341c1ea851320ba15947bf826523461dc471685ab009a19e41a186a90fea095a0c2c0690016075406784168017033c06f8acd0442033c03480df00162b3c563806909f61f743bd875b0f061bd413d80cf01be0dc44f089471296))))) (q (q (q (ReplayFast.packedGroup 6 0x33a41e8810103ba0674220824b1b4a15c45f884d1097a051c01681f903f645b43be877f1ada1cdc3808eeb08de0ac465a84f3001e075c0718b5a83f32fec5af8fe3172d07761f585710b9e147c784419d87d633a4259418580863fca0bec17d11a1026e8308cb4807700ec0ae8d1c809b01340308c03009a2ae40c2809b009a00d48cd80c3033a08bc5ef419d8b9e090441f418592fe026a067c22d05823b9a04dc09b019d05f647186cd11c9033e0268ab8813700d404d8213009a0e3406780c317be08bc0c240cf819e00d404d804d09ca2f7a067c04d1855026e0268ab9009a00d451c83eb0ae2174c7e29183013608b406783c902f9033e1e48cbf0965026e0268c2b079200c404487090e0207ec2e98cb5001e478c643404d806a01840268a33013601341ae409b87d6033c2c180a90ae20c7404d4185848220a204dc0cf009a00d404d818503ba24540ce41dd87ae14fa0ceca2d071627da0c2c515019d026e06791e9009a0f342c180a9006a3f4c6588185122a110422b845501360f5c2c180a904a23c140ce8de917e227fc264825681373f4c2c180a9145a287452b8d33049a361478281731bd21f84504404d80c2026c55680cf0b0602a42b883eb063a07741eb80cf23d2026c0168035009a07e41b682cb1272437449e42cb87ae47a4016858301520b2c24b84c9154202ec274c04314e107e60ee81f9019d125e53e90dd15350b2e0ce850b0a0636dc695404d819e160c0548185006a032402641f9891a13da0eec09b03f2033a04dc0cf00c213a404d81dd0ae2173c1eb802d05963d7c349822d1a22132460a41dd80c2033c2748496813713a406783cd00c2026c1eb81dd0ace32c42d7825121362c222b3c583015206ac128822d130a166a04dc4e9019e00d40308567013616bc48a8b1d1a7e2f5a2d7cbd90aea2c7a04dc3cd0b0602a40308cb101362454220845708aa2e7c4d08bd7183a3c1474a8d331ce63734382824d00822da46468e691901159e27481dd019d14a60168b1d0a5230720eec58301520772274c0cf0b0602a42b883eb0a2a13a42d7831d07ae0fac1e68583015215c42b381ab04a208b41e2869f213625647734567a3d2171c2b38d2a8b8f257c4ca8575808639ca2b3c45508ae160c05485710ace115422b83d7005a354c2ba8d110e0a06742648c8f168a3fc45e6431d8b9e147c91a87590ae2173c7e283cd078a40cc18e819c8b5f033c28a84e907d60f342c180a90ae20f1448a845708aa16bc11789930acd16be69281aa89d3033c27483d7079a32c42c180a91fa606ac116859b8d3e3b9a2bac58301523c12274c0cf079a32c422a84570b0602a47e9857109d2159e1168f0523b113a606785150b0602a42fc89151ff2282c2744515922a13da274ce6d1ce106161f585710ba63f141e689b51962149422a8e7f0a161a62067c03509d229042b3909b030a14541eb825109d22f9c28a84e9019e2cac2e9848d07d615c41358d851e5605cc3518e7b0882349c2b6c3d70ec60fe22b3c4e90ace033a28ac4e9019e145484d85679e4e310a28ac0cf09d2159c5958515019d159e6208b2b0ba60fac2b8826b1b0a3cac2578e7a8a7f094451445399432054c802451787b63df2274c4e90309145613980351f5913a6268803120023daa272cd33093309347d6438f82a6111c6a34185958e033c1c7818512fe2b2a208c42d093d06161c780cf006a0d748c383eb0ae2174c13581851b0a172473d84af15910e3e1ae80cf071e3c9c565438fa13629c21aec03513c1033e06780611815033e01a838f019e0d7429f84e503e608bc7388041006a434a1aec0310ae20fcc2e9835d09a2056473d82cb088246621aec58301520d720cfc0310a71061622184c307ae09ac2e984e9008240f46a18c81030a1dea067c061033e2ab46058061006a28cc28a8b191d2a1c1464783db0a2e375c12680cf1819067e01a8061033e28d458d8bd52136397c60c419f806a0184556819f08222f4c0308a33173a303458c89cb0e0a323c1ed8dd7049a15c43ba85710ba6126229fc061146510460308571082228d458d8bd521361dd460c441180c200c429f84c307ae40f4688877d045a1c1c2088f5f174114fe018903d0efa1dfc38387010822286457d852983f63f0a0cfc0610ae214a4723819f17ad14a6030803107ae391c5128b0917aa010c26184e917b23d7c1168d108a23010c84744e9a4b632d2058c529016100d601a85830152144401a8583015213a21eac4d107a9033e2b38c14806b00d42c180a91d22033a29cc15909a20f5c8024515a1ee3a5227bc3eb1f2612ca197cf9d065d102e2688b2a82f73e745f5403582f614542c180a9006a102c1f584f6881715c41e88dd31b0e3e7402a909d074a102c2478dd8825f04bc0068f508a6b00dc20b45158b0602a428a45318062401228ac17b1f3a0fac02a83c9213a43241d285031bb2017c1cc8d9f0d16031471d8c9b1bf514461f5803909ef0e941cc919c89d33e741f580550792427486483a50a06376402f83990812367c345848a82f73a440bd43938e5e3dea0bdc39300c22c64030817b006a41d4674847b1b56302c91b8b9c82f705ec03080c5048213a4272822f155913a603083c9197e36ac41e922f09c113960308bd289732f5483c8b8e896b325c1d044b38ba608f48458ceb1acd) (q (ReplayFast.packedGroup 6 0x237c26d8f2f02de08b41408287049a06a46c2812702563d9230dc05b007a31fc80984eb1c3d0afe1e58de3057d183e02e8c4a8ba33134614805d0ba203240fe8ac90c3608cc7cc824d0c1d186e6258b2d1a7e290a307ca43198a312a2e8cc2900ba17422fbc4fb11e1174600585f7181a0e9430480c505be0f1c2e88c1e8c130e9401c924b07da171c49445f7801617dc04f80c505be30342ffc03900aa0e9471d8eed1c8637622fbc0390016312c5648b2d181a0fcc92583a50f46045e08b81bb0bdb08cc0fa8f868a3b338c28c44178746147c1f58e4d1c3104b601e83a3055a31fc8098fff0a0204b41b640498f0601243bd405d97d2313461485ed082e147402e85f7018e17fa302c097032a141441345ff879e38541d18c7f202611e427990030bf117de2fe8f9d079e40b427985f68bfb08b489e45f9846217de59689bb0506313a2f6c2bf1851105e614805d0a3a17b462684170be7031c2f8c4db1a4e214a20bc3cb0ba63e7402a83a318fe025426d8d27046213cc01e88f511e2023c4e98b3f18c622c483c815717922e2420b88b51ba917b60058c17163a41e46b98b9e8a3b0174614851d012a49b415f8fd307da0e8c15890131f36107c6c4451d9852017404a82bf073b0fb41d1901318fe016c1ce851d1ffe0db4838812c89ef13cc10ec23111e101765f48c2900ba44fc570821d018a2d041ed8d0d18ca002c61083c71bce174c5c58a5d1d2a00c40f9811d008622ea10ec05d1852002c61089d515c244fc04a83ed00b61e4463a83d91a1a319427b82b101923e6c7cc821d107d017602e8c4c8ba740b47ce85d180f64272024c0490e9a1e848c4421f9ec641da02ecc29043e174402e8b2d15923a5438687050e9a1e846478c4f137626f4023405d878e0afc1d187911c4e006c02e8f290701174604a84f70192002c6068fd307da3e641588f9b043a08c441f44f7812a0afc271c3c7075200e41c0841f205a14243268fd307da0d166c48f9a857f002c606421f98520b7c614821f0016032404a82bf068a0e8c1f6805b1ffe24a467f89530a46439c324836909b6394a1a2c7a5182e42f455842bf9a260afa10fcc29043e0b7e26d8d2709ed087e6148039057e0ea49258f9d0462086649484db1a4e045c47a8219043e361447e81150876182420486c5070a243427988f10b950afe0058c171562076e2688233200241da023c2330aca094c1f391cd1986329c68d8d3b1cc60b7c2d681db09c6011c1a282be8b9f047440a45c7a0aa045a2d8c23f118d16be158837b07da363a2bdcf1d203a0dea2b8c3c9219201ec82145678d8e137a29fc0310f3114a61f38ef88a2b41f435e866d07890d063c1877b0f421e6c1a0441187da016c35283d709921dec2088fed0f3609342878d851f6a0e8227bc0c510a510461f6805b09920f8c35287830ef63fb43d0879b0a1e372c1d083b508211396109838d106d12ce12390d68927002c24944978f320eb48f840619306136403043cd877e3c220eac3ef03a90cf622e833c87171234258436d8c7a367a164c2ab05910d7622d8ed0813315ec04c434187c616c218ec3c71b2d0b2e01a8dc6859345448b242c185924852158c3a3241101ee1bc807a855302043bc42a7874a36ea128cbd109922f5a0cec909033a242a125c34f226907e6265914683bb243448586cd11fd075e32786e4833b1b24486404d80be013206dc0db004d040647588a711c103f61ab8dac813311748a940698c7a1812030c90d12121b4447f404da1ce3ae46ec4035809a498c026862d01fa01a40308c05006a01341258341162e401c034803500c203f45188043009a36945b1824b132e055c08e8ebb0132301a07ec04d24c601341e8810100d206741258ce903ba26a407e419d806a01a451c804d006a0674803804d19d236940348035033a0e34109805b042a07e426e8127130645a4439419d809a460c0fc819c80d301349318251009a160c054824b00d203f401a82a7007a075a153c04d0b0602a4125809900d1095e34d861084a3160c05481f900d103f61e8857107de0f1422d85cf1f8a03f20fcc04d07a215c41f783c508b6447c1258da5006a00f4720809924e63f4c782916681330f442b883ef078a116c2e98e4b1f8a3b1a034c04d006a018404c8069146a28dc6d28a01207a00f43be86370e4a19bc50a4069806a013404c8da500d22934503803d0c6e3f8c50d4069806a013467483d1020207740ce821307d6026452a824b1b4a00f425e863724e6051c26e8a4307ae40f46e4877d0f061dec20a87250dea403427982a701c607d4400853d0a1e2864139806881c727fc3378a1281330134674824b00c2038c04c8c17183607e47af8c1883f336945b391b90efe1c0408e82b0813301341258f5f01c60134125803500c200f404c81d7868249ca04cc24b097a051c2c180a907a20264900867705523d3c3be877f1ada1c04934852881c70134674824b1b4a0f4401a8101033a07741098cd309ba075c4c1900f01c63384439811d16f1038e01e863719d20f4408081dd0882092c6d2857101c607e20ebc03d049615c472083d1020236946ba901281c707cc26884bd028e334c01688d9201e21cc12883ff0efa1dfc6b687250e6e1c04775846f196a13cc007800d03ae038c5bd8ecb169d09466258bb51ade2df20fcc03d0c6e) (ReplayFast.packedGroup 6 0x11427281f909b614443b79071026b049c2e7888e812f1c8c64a408f851a011402e848f161a2f7c01e817f011e031c04b8cd5032a049c2e7880a811f05fc26583cb0a22427486484f3026a12f4047822d1f3a23c45f7413582ca11f409a448f808a2f9c0228b0d09b60174022828d0bfa07e40bf848f018e20943b08194891f17f426d805d088601140fc8081091e0a342ff85d1011d17fe0058b091ae612e22fec28d008a01745f08b0b098e05fc26d85f59ae604d2146c045051a2a822c2c16d1ec90a3602e897909c9000e0ac84cb07ae3434802828d0b0a000a2f9c00b15390e3671d8055074a00e47ce85d307720e341cd45d19f3a2fba2e7ca29023a2d6a1cfc63b073d14460058bd289cb01145ef417b82f62fba247c80710d9011e3a687a1191e011a210c2331e710d2e66d8f0d2286066a100c7130149073e376834b0dc5011610081cf008a0c6e0058c108403073c02e80450636108405783a508da0802210c31b007a0f2c022805d09ca10841d1926d2026107c1ce84cb018e385423e885288430c6c27281cf008a017426580a90842031c1ff8cd50efe1c042888a468843291c02d83ed1fa600f41ff877f0e02123c03681190a2205ac6f48427084203ec21f82e90c56184427383a08a23314c31c8db489cb011418d84e5045617ca272c1cf00ba011426d846d0426123c46f431b839e0c6c566449d80521442247c1f303ea297a236c4c3188910e630e8fc6886317d4301420189b624120e7c1cf015e073c022805d0996136c1188200881b002c60540038006002481442dfa01a10546c94219a136310a0e7c04506360f740e780450432031416f83c70ba6023a10cc045012a073c20681cf249610c41d28039008a39ac10c4431808a119c16f804508ce073c1d28039249608c410cc08f1f3a0862206c3c709c6378a1f1c1f509f63c3a1eec00b15590e366b1851c8717002c5b241cf808a002c18d8aad13c203242f8838b0746084c0e788368717346409385cf15050c6e022805d07ae132c90d42e79bc2339215fd123236d07f67ff91731b0907c6118802d09f642a465a41e9898629020e7c1f303e106a637682e70dd5054602a840d08123974013411789c603142e940e5832a208a070c3b9213901160228c2c811f0e9402a80391bc60ee41cd8d350c4207a4047840900ea1462047cc7908d901d62fd8f16808b011408b807501c20394047842704260e340a840e599aa18c2047c117201a038402e804500ea023c01e80c700b60fb4109838d11ba05440b582e9114a0e842738dfd0a1a3b7c473862b11d2233416e80e482a3049c317887681c30174022807509b60e2c109838d11bd023e1d5808f1a32049c317888c811f136c1c5890480eb045c02291cf022e011402e808f017201d420a80af184e1744593407580ea023e70a816f0c6901d68098075185605442fe901300e601d40fa88c701c2023c0e781a901f60c6c46940e191ba21dc46380e1011e22920e7c43116c5054661584db071607d446f4135832a22f208bc045022e032427241179572011409a8117074a0f1c60f909d02a203142ff807a82a30f1c84e841f074a307c314864d0e563f4c78c8608822f04d4022805d022e136c1c583a510a6031492586090812123a08bc135074a015401c804500ba42741c283b909e634d41cd850f022e05420c1c6e5093a36120a8c39b085a08cc6198159098e41dc2218f1b0e1a1c1459485bb0f360f8c2c48c3f075e073a09ac04503fa011402e8183057e2ae41198427087205445938c0316d6012c09a41518e5608cc20f8427084a0f1c61589ad18062dac79c81550e1a1c143d08c8d0eb619bc5d284590c1e0f740a88c2e87bb0f7403f85650a2648ac7d2460f935a22b4746847f185d0afe0c1805d057e2ae41198c03164e012c72b9127174a43ec5b542bf9572060c022805d057e130411980391ff613cc1e38c2b0c1e3ce438687050b7632342c7866f0cee44dc5d242bf8306011402e8233009e00e47fd84f31856300c1ee82bf0c1f2dac1898ba5006217b4009901a857f3ce40aa87050f7a1e6c1da8565057d060e02e84db03060314319418380ba309c55c804f180600c403f838b0886060c8139181185d060e1ee84430062060c81344a1888605642638cba873b3f4c1f682ad0562183a115c03d055a0e72022c045045601740578a3909b641c46138127071645a4409823110fa023c431815716d50f8e1f1879b0f6212847068fa6808b0114115805d019219046f38631824e18c2320c0c90c6b136c319c38b10a501161158ab91472300c0148ddd03e601146854631902a18be8b48a388c5b260c42945d18ba235cc006804b1c2e2e6a115c22b00ba18b426d82310716080611f88f480f30ea41e580390172013c880820100f118b66f6822a8c1f36241e245d1924a3c022a9c1152281150e1d4854d1f52154c67191df23520ee42a1902c8aa700e484e8385077237f469a454d80aa0ea42a9854d223240b2115c3a904560314426422b8ba208c4395822a85773f4415d807c84570ea460f84f31b3200e44d68ab916d608ac0aa87bd0aca30ba302c6b10dd5174602e838b09b60ea448242bf99a230ba02ecbe91852174402e860f057e00f431680c70c0a17c2316c2bf0016303401e821303ea18b483a8d268c5b00f41ff87830e9a))) (q (q (ReplayFast.packedGroup 6 0x61c05881150865061e0af818707da016c6ab835505f610ce7ff83a10746337a218c4d1023a33c21d8c3ed00b6168c69384db103a02ac455842f032e0b3c1ab88b30b520ec4457442f85aa04541d083b18a5a0ec42174395879241fc73d83950b7e13841d084351d8e28421cac3c9033212dc73d84bb086a3a2c35f8ec70d1e16621bac4671a4e136c458413b8f8604ec75643518792066437c85731c0d0bee01f82e9084610ea14eccdf07420fe4216877d0ef61c1c3cd8deb21aa2b72050c11f01420a743b0816907b23d3c3be8d6d09a22bf4896841520260e8c597849b15dd0a76050876100860f647ac8f4f0efe1c04750847084ab0704112423788463b4a104c8671bd50286060820906ea08dc53883d900863d647a78ff30ef6323c05080a302e6093484d8a9508d22b6a11bc37514e20f642338081008613447ac8f4f0ef6323c05080a302e6093411c91bf09c21fe47db84410cd50826060811f06ea29c48c1843107120f642d184670102010c10482471f121dec64780a3049a095414e84e109a23fcc83c9057107a1fe442582370e7e1cf43c4875505f621141a888590b52169c4288f55072a1114219884e8413010c571849b1fe63b6483c8a8715ba05cc1048a968863119c56682498bba0e8c1e4837b10e23c7428382470862006c3d38db323d5047e08f80671dde092224dc11d0c8509261ba8aac823f047c124800b16320f647a7877b191e002c2b280431eb218d40508fe702e6093424d800b0ec22e7224dca8d08d22ac2124cfdd023f0f641ba800b023e2c64005909b181d047e18d83dd0a0e177401e824923a2047c806437587b23dba015c02b06ea41045c64497807e381491c850707550dd6015826b06ea125c689805b1b0a42cc0b99041093612745658d150efa1dfc3928701152240c40068cb4893b062c564449b84d636140b9805b2166344c1f983d71e9e1e0c3bd86f50f36126c21683a10a1e040c56544978056125c77783dc892f00ac1ba80030052056411d800b181a49bc60a4375806a0cac02d90b3159a09ac1958f6d21ee36140b98d1306ea00d4325838f03f6314a1bacd85006a062c626432b806a0c6a171cf0721e109a617183eb07460e6413442e38bae0fbc1d18e190a3e0e6421b84352246170c3ac86b918ee373c2ad42bf965e2c644ae82698bae0e8c13482be8477133c33d8496820707ec711402b8056040c1ba83db04763dbc567423b89a20f6c17180351599040e015823b02063d6402183db159e00a4318849d02b23abc0b98bb917020824627410384760f6c015810309a20f74171c0290655040e01580c10476040c01485168207119c8c184d121360b8c36384e110a6175c4a7895102050b8e4a68acb04d22b4211dc02b230608ec1718a7b1ec6272a171d183005608ec223800b05c629b4268802902a624dc3cc8b1d0cf649bc59242e3a30600ac11d85c113961c342dd82350cb2272c383877d1ab624dc17186568b830fac0608467127213442e085d914ee175c70c851f224617c48d588528bb300b468a84fb03f61df439b91ae8b8308b48cd8263235a06fc68a90e50efa17646b6884114f908ee11d865d14f62c1457b815914f608d40af82390b811976723904114d119660d583af24e10b8e4ae8269166908ee599800b16320374060846714e2257409384d10c6604744098b2f04d21382015c02b1eb22ccc11d82e28caf2cf49378b4485c705a4577423b84760b8c58c423ba30608ec597811d05ee3452325c035176d192601a8c108c832c8c01a8b2086eb2ccc159c035166100ae145800b00560acc0b48b4a85670acc015909b06e90ace5da919b177108ee1d18c7f0a02404c1e58e19082e447c1b641378476422c15981371ac911c60b48b4e86eb05a4574402b823a00ac268900b15f90dce2b2844707b240dc436877d0ef60dd41b98d6d1bf211c432d867d0c81190e17b8f888c8319e4766463588863eca27fc23d09fd18ce7c787070efa1c342dd84fb20463d3a318cf111f4118b62c584dd0c5918ae363860f8baa01720c4c04f0316062429a418d87d206348ef4603849a143c16545ff80162aba070c3a500aa34d48d480f301c117f61f48efc8a97152c2a88d3507724322210c047084117461ec8b1481ff0f5c07f458b8bd600d42f440478e1a011c38244f980162c6227ac4cf1889139626784c918c1123e346869d06da18ec8d4448b806208d47c78d4f1a1d112e1ed83d714e90cee01c833a873b2c647528c0e80d30fa403489c7073a311a224c00b1829036e1cd905501b510ae1678e4e873b0f1c18e83808677153466e428d8016304a0c1c00b181d05ae1e480391d220e9484e90c90a160544215412b8062197a083c2d5091503fe1ed91e681c7012c11781f50675017602e804517d9023e5ad866f17210176146803d07960114047848f17be14441ce808f00ba0114146848f17e22f7c288876f01fe041c84b877d0e4a038c5ad8d6f1721041e047828d00ba01142478bf117be14443b780ff024e0fb41eb8467007a0f2c22c9073078a08b42b18beb212e40bc3be877b09f213d4683858b0b9e1ff43ff875d089611244c68989216903fe1f6805b0ede00f40b584271bd20ba41d08dfd09ce143476f862b01f6467c07f812b020e457463e8182873b49b41d19013083e0e72247c08f051a) (ReplayFast.packedGroup 6 0x24a42918fff078e47142c081150d8a10ec20f91ef09e637f42a082351aa61c342dd858d0cee120484084de8433039c56741a1a30604ee7e9801c8227044c0d08ac7027631840ee8937177e3b8c4d98b8483430684622413b87920fb402d91c51cbe04ec21741a187da016c8e292171cbe3ab466f90e28227039c623409b813613e40d083dc8137026c0019183052a0adc10c8b2b08a60f1c1f490db168e25847c4831d0efa1c1c6f581470906130422781128433000c04d82b7052a086419090db18b10c868888f8884330adc20d821885ef426c5c142b7852a0adc27e42b99a960c7215bc2fd052b29c45639183033a255484d801d15c906760c2819d1f1106161f483a3073200761d183c707d20c7477e83811fde00741ae8dce8137026c27c800b181a002c15b8c128137000c8c1809b052a13f414a818509490ade7c483710ef50a5653881851591066e31e839e822700a431c900b1661043e34f82470226137c1e482f7243102f626086930bbe47b472d88a91eba275a04dc0ff013602f456680c10642066c6f38249021d066e124802901fe40140878147007e109c6f482e90336178c26f8852833708e434b836b06620cd482982ff05720adc286860109ce0a52087c029200a0ff40aa877b191e2d5c5c38ff115e902f611c80ff0792397c2bb91dd21061b0c05e80290182043c4c8869f0336130417b81471b810bde1e48487090a0efc773837907310a76213918a833740140a381550792137c6648487090a2154773842712dd043e4c19087200902f61e485772106397c4e7829c813708e404d802905ee0c8469e906f017a0d4c087819a86432ce40c28c6085ef0c0411c80ff079226042bb91dd210608a4012801f038239044c19005028e3e8c09e82d721f1026e56689811cbe026a14ec3ff0ef61dfc6478701053a2b6c53a804319690a7685b8a70813713b404d4249899631320eec46d18c1026e56a8a730086026a0cec77f0e022b2c035c4e91969000e0018a29000601ac288413588224912035c003049201ac68984d1026a173c5f5815d85ee0ffa09ad071230e01aa047caab08222a92035c08f08ce08ac04784d1026a0e8c064829d19fe13447ff818b09561fe45c88bef00d62fb209ac3a31ffe3da478e837b0192049c2e7840919fe16f4409409d9dfa373a047c09d09a2023c2f28135024e2fbc2e783d90ffe0fdc3bd815d229606720aecbff09362d8209ad07102b9023e09a808e833b2d2424d8b9682bb023c26880c9026a17941ff877d0e0e084c41b8f6d13b904d61f68fd32306050a047c46703f20fb426d829d0796023c2f2805d0d8e1454030c0610ca2187c0ee406180ba1b1c26d8061033a0c8419184bc811f119c04e829d03f236945f790370efa1c940478be8813b016c04e91d31ae6032204ec3ed08ce07e414e83cb06a2179402e86c70a2a017436384dd026a1b1c01e83cb02ba3a0c04e819d064201821a8d1831fa60fb414e82fb807a3a641218577236a3904657429d8192119c0fc835509b6049c2e7881284db179402e86c70c59050e1e4857704823ab483f8f210285099e67f8f9907da016c756826d072e325c789424980061ea412442619dfa381a124d0411541080e1ed84c3088603b48d9419f8c1e2fc208fc92b162103b6647879b0146127c126914c80570f6c2e840038056000c00440a1991e0282004c00b1465000e015829d1dde00ac14e8003006a344c52389e10c662912001c02b053a460c0cf800301da2924268846703c20e542348447001103b60768467048e0924133817305f627ac5119257141d03b679e80ed023e27ac5118a0f1dc2296a08fcf3d08ce07841ca84d10013002452340ed88ce0f241248a4908ce136c26881e102e20ec450c80ed1485000e8c1829d07da3f4c233811f13d6288c8fc844709a2000c1a88a631fa609848e28239032200c4319823b14c2299410191c286a308dc1a882471d8e43c433b853e80070a7423391830866296c0018a62823f0fb47e983d908621344222811f072911a60738a20888b08dc1a882470df23b1c22090f1082a19dc92a443188ce10cc1ca846723f23cf42688009080b29643ce8a20872b039c4f442fb89a2047c4f0419f80560a74374829d14921f140738a59033e27a214ec2fb053a0dd44f08a4913e6291c1ca926f006208d424a8a4a872b291c0018a4286eb00d4524429d853a0bee3b089f320f22862050c17f014218d214ec9e1030f0f643e6411f87b200c429c400980fe0f644368009200902868678fca805700ac0508eef023d02c667f83ed00b602c208fc02b09a2047c0508187238a05cc7c4877d0f0a1c1c39a8f6d192a2a0a133c3ed00b63f4c4458d8504ce0e520c3c0a101ce134408f80a1030e460c1f68fd307b20a747b78acc853b091c37c8351082a110479090f10cee36347c441878142039c8c1811f01420f642d18187053a47140b98acd08622dfa14ec467079209243e281e102e20ec44458374830f119c2198187238a00fc1f6805b04720a747ff83a10746337c8608404853b05cc01f84671a4e0fb402d81150c42065c21d82fb004e41142048147077a380414e4187830e4712219c3ed00b60f241248433238a10be21791dd032d10ce1238fd302be061c66d888b1e0e3dda058c42f01610d561f6805b12a633fc01f915d004e)) (q (ReplayFast.packedGroup 6 0x84c17d803d1c8202c41cb84db1a4e14b41d0840f0876119416386530cce19cc336864f11c6233c472810111c20cfc32d86130b6502c61f68fd3006a050a004c00901622b32004c00304c202c40048b311a7e314a14ac27b03e6084c41b428b800609ec8c340b18162000c2ba8035008615bc56740b1801202a41458a710aee3f4c1f68e7b04f20fb47e98003006a0f242bb827b01610a2e1308003006a08bc014918f166509e622b84551e0a2642058c2410286032431680b10d2a10042cf425790ce0a6a0cec029033a000a004c00304ae09e456680a90012044c9058c5880130a2c0048c4507b6486c13d84e50986011463885d518e500261458043194e323c3bd800918890a2e11780291aa61c146478e13015206149168c590a3e15f408a84f518b509e604f827b006a15dc1d188710a0e0dec1e4801f048226442cf90a104521a6c13c4257852a02a412b8b310152095c1308acc84af000c13d85770482095c1d188710a0e0dec1e4801b003e46944c8859f03364284114869b051609e61a692591d2e09e214dc22f1aa5095e120857707d20e8c28383c91cf60e648d285fd0b3e116c12b42959a260aca145c62707920fb47ff8e7b0cce102487c846484c3000c13d918d1f5904561f7811484a30f5c596424b89a229020f4d1390361067e005803518250676117918e82c3062c67f413b87b604ea06ac4d101a904ee1eb89f6822b1acc2ea85c2819f0f641eb8bfc80d700d40354009a07a3132001c00914520454001402b826a0172001c0090056033c8c380350276002c5ed800312562f62001c0cf006a002401591870276002c5ed8f8f0e0e1df4001914907fa09440cf4003819e00ac3d780028277461c2f940cf800600ac004851102762fbc5f68fd307da460c1ec8aa103560fec3be87071bd6051c34f83c7019e363c244413b97de3f74550411f87460fb41e383830702142420f810e805700ac08ac0af0005043e1d1839905620d12015c0092306002c001802b006a043c5848a6b1626044c08f410f806a2fb428882fd021d044e1e387911c320e8c00d863d070233ec20b410f878e460c49f909b154e448c1588dd280570024586802b0012010c7f98be88057002458680090006002c015810f0226045486d83211801043e54e90db155100ae015800b057e043a08ad09b17b1044e5e991830309043e8c18a9d033a2aaa001c00900062f9a035d0db022500260358009021e000c035829b1481043e0359183021e278401a8269148e24ac522410fa306000c0358a41021e045414a89f2822b291c4f980e71491043e8c1806b0006290409d89e1022a0f6c52390db140a043c01781412009043e0a3810e827701ac09d41418996290a09dc40313c1045608a814102c207a409d8405052a27bc3ce89f683d3436c523416193d20a544ec41419bce04540b08583125605020b0ca6101ce27e20a0c9d9072a27aa08ac9e1027604540a08161021e051c68181659f1229220b0ca63144229647c4814b0fa1050609d809f07d2114c477844e82770584173411593c2379c4958fdd14c103560f48a4c80d7000c03580d50536103206ac00300d6045406a4137806a311208ad18320b60a6c13483cb07d604dc0b48b79022a2bfc84d8bbc822b1bfc59540d580d63bbc035800301aa10340058b19007a0f2c77b81150716002c37f8b9c81ab01ac001829b01a9045601e88b881ab03546238b2b1a4e40dc3bd8c8f216e310206ac03d230603541228c471f121dfc3808169165647dc17b40d587d20e8c1cc801d05160e8c809841518fe14041f4839907962cac5d8871d04c22de204dd013079605940a085951e6e3d9c39380211ff901ae04d813b00d6000c06a8103022a068420641158016303449b8b9c82071ebc20640d5a306000c04d806b027600d4081811501aa0f5c62640d5806a09ac6c28115049200a468883f9045a1df43838deb1c8e051c8f2920f1fa6016c01f84270b0a3a9c174824b069203547ec869d0661045601a87af1889040e04d813b000601ac1a88103078e0454689892b176a24dc62543518f5e040e6898102857f08d40d54209801624ac607413b8006026c035813b00162c6404d800300d604ec005803505fa304209dd183006a04ec598803504d2426c629413ba30609a4104813b1256460c00582bf064708d435a4209806a3114081c92b188501ae04d800300d62b1c1ee8035159a1ebc13581a107e6344c6c28acb10ca040c1ff41a1878e045622c847682071e0c37a817315222b2422681030ada143c351905e80d70f748c181150276112c1348acb07f61dfc380806a82770f1c83541158bfe29cc134909b15a9044e1f6805b238a485c3e291dd19be48340cb409b8006026c089840d07ba04540058e5f07563464609891307150456005828d01ce3042089c09b0006460c0898115027608241918295066a09241fc877d0e0e37ac0a383ed00b647140d08413241d068601f842705d23a9c0d083a0866b0f648be4323a3062b3414acfd307da32cc11e859a84133f4c86d91c503162b3462c90db089e483c104413b82760a547e985af238a05cc6f382490c7233c45bf42959fa616bc56642198f5a1ada08ac113022a0a5410c42b7a376464214acfdd125631520d0cde90856457208ad183034208642c183ed1fa60ac47cd85630746) (ReplayFast.packedGroup 6 0x36a4838823f044e325c09384bd118e22fc188830d06320e8443485eb0b6e230446188c905c21b1c46583390c3a3e5c3f88753023a0ad205dc06d030502c61188c84813b24a406d8ccb15e10226004858300da000c0f9827b0426179411885b080db01b4044809d016202ec1ee8e19059a044a05dc06d013a002c556800900060224036809d0176112c058810307fa1df4683877b0b060e8c28f83eb0f22386420b8399008210b41668e11224613cc5648a7101da080c1da8e6b0b1102ee005806d013a02c46898aac81630024001806d013a02c40c0809d00da2b3a058c06d013a002c556809d074624a41f6808900da000c13d80090b0602c405d8ac9099201748c185411fde47bc212810e8177027403680892426000c004827b07fa1e0c3a68499220502c61d18929000609ec004858301123ffc05886c700ba45fc001809d011207cc15f40b1813a02240368009000609ec2c185e7130613643e7805d121a2b243528ace813b02bc05d809d016102ee05780bb013b00f483a83a32026022420b83a3013a02240ae9013082a31fc2798003001209ec0638d2719a63854116814711e23724623415d98fe13cc00185f90011027604e8d1307e602540589151103102c6001800b079600f4044827b0012160c081815d0efa302c11880d700ba175460a409d815e08ac05d4089813a022403681850162252408940b1813a02240c2879100820e8c64c8e190a3e000c13d80b101860fa41cc806d001229c4563894907b608c40f991231c3604541268ad11ab21734112867b099e12a418b8856830b0274058806d000600245678181a0ce29c2058c089013a0e8c036800304f63eb46898929049a143c0018009159e114411880b0813b02741e7845301120fa46b28089013a047c01e83a3079e0e0c2798003001209ec0c2829f03a208b44ad8283138d047e01e82ad023d027604e812d800609ec3d4409d811202547e983e9007a0f2c09683a3070608dc04e408980da002c55680af011202ee0058c0b0006002c00484d1182640dc118877d11e235b42798d73201a17bc5ce4089a09a0224001800b163200b484c4089801602246058003001208c40059131079600f4001800906be035c6ae408987ba01b60c0819d010a02ec0368003001208cc01480890e0a323c00584f91c26304a0cec3ef0e3202ec0018009046600a4042806d001613e491684d1181502ee05d818180060024119802901121c1c3be808500da09ec2c1815d0926017422485d50f4a0fea0aec00b1a460ff2081c00304f600242c189990c1e260a05dc085033a0fc4036800900063774386874d001609ec04a80c91826266c30682af20da09341ac835f020602d460a84d11dae1acc24586771b3901b6004800300da02ec0ae83a31bba1c14647870d0b7608cc014818107d6386420b8399059a3844891811309e616241d782af243e09344c185d51bc9060662790b71665057605d806d000600246ee87070efa1c146478e13212e2cb205dc00300da002405d83a307d20e646ee8705191e1c343a682330052057428f8e19193210d4157824d033e06041ed922d1bbe025489185cd0d72373c70884f11c0e188c2ae81ed034e0a1a0cfc79100360e8c1e38f910706158c3f941818a3e0e8c1f4839912b62cac8919021022a2cd20aec02916660f6c9168ddf034e41b205dc00300123774383877d206e1c146478e1307460fa41cc895b003a102a036c009000601b4001827b1f5a0934689829a81631f1c3a78d3080db08c47744009801601b40048a3280db002418d80b124c600240cf80b1001600240c0825700da305c60c84cb02ba04746d28b6680db000c0f9803d1d32051c26883d91e9e1dfc380877d0e4a002c05d806d001a04746d28d7316d23b2c5a542578162002400180a9030207cc01a800b04f6095c4ce802d0e222c6c1f8814284af0024054826107e200f41ec800b1d3246d40a3844108b6134416f8ec71346190c08e8da512cd06060058c0b00163e243be8d6d0a0e32b48bb85db1a8102c6004819f0006002412b83dc801302c40048a4681cb147c89185d5022a0172058c0b104c200241ba80090162099c00189f304f6072410989810006094c86d827b01860b8c17389e713b607d40c080e485cf000c1298d3314890b8e00189e51a66295a133c0b104c20024058826700060b8c4fa89e301aa1062171c0090162099c058803501fe000c00484d124362782133c0350006099c4f989e1148a3a94524427987b627ea133c3a307d221c400d839b086a15ec28383c90aee48fa058c009148e099c00480a924c600d47b4803d07a2016c1f68fd3000609ec2bb8243236a0bec05891f51c82035426d83970a5a0e841ff840f192e1e0c21d8465016e1d3416386670cda0934327859d0bd21b9c1ac92510509099e00480a9148e0fb47e98ead04f200d417383ed1d5a3f4c001827b05d20904064862d04ce1a5417142e9806a0b9c1f68fd3000609ec0a142e787da3ab41d18f1d0a0e0dec7ff8409203a0904878406189b2018215fc00304f6032426d8d2710690a6e1578ace820309340fe4009801200f483a8003020200240f990710c7201b4380877f21f9047e01e811e820300240808261800609ec80341018012498c0048fd307da46d412191f500b60f442bb80350152000c13d8f6903e6)))) (q (q (ReplayFast.packedGroup 6 0x1541f4839b086e34d404a800300d200242c1819b007203142688e3b1bf6358c1789037024645fc0ef8cf50a321dec3fd83bb01e2452c786881f1a0a2a2a034c0090b060004038876f00d2033c03681f907fa0174047800100e207e48e44069800201c4004916300d1020e0418f3080d30004038876f001201a406a8aa322be158206ac56500020e94494850f00e21dbc02a84d1206e1df43c187070f4216b4126852f15e205cc7c78665151501a600080710ede00245558bf9046a0004038876f1a1a2aaa004c583000209ec004806901ea09ec06a80090b0600041d28c7f011213cc02e899904390356034800904f6160c00080d501eb0314076c38d04d90356004806901fe09ec2c18001074a31fc80984f3082a022402e86c71332137406a8b3b18c605fc2fa40d5a2c219ec7bd822d0efa12f46b68edc811300041d2901318fe01542f2854b0a821a4467191a880d3002413d8583000201541f6876f00da017403492131cee08cc1ea40698012160c13d806d00ba266490d80090b0609ec036805d00021dbc0348ad9026a2b4a036c001074a24a492580550bca45fc036406984620004268827b074a24a4925858300aa02243db88f100ba13cc8bf80688177338c348408984f600041d2876f09a20ff43bd879b0f061d34494924b0b06015456f81fd049a0e4c140805d03da1794036c54100d3147434840098462000401c83a504f60254001858300c2031400483d900aa01b410f8068810706441388d8480db000404a800304f6160c03080c5021e0022030c00100720e941f4809500aa0e6c21b8d35033638ec6fd8d6305e2048c19d917f0a32216c06e8c8310ba03bc07a83370c2a07044218e0705ba194c18182b50dee211a004c231000201541f48039074a025400180091a6e343469a850f091a01a40308155210e06245bc40618aca135404586830e1a16ec3d091570b5616b430c83430caa3f348464009a436000404a8003158e00041d283e907fa1e0c3d0877d1ada015469a850f159e159447885ad09e6093428c8af1082a44b45484003874a01541f4839b086a34d40cd83cb18fe404c27386291dfa1842000c06d001628cc04183d700da290c00183c701060f4c6808000800703b4041800100060184042806d04f603240048da70275002604183db00da27cc0308085000609ec0648009046601b402d91d323f240040454083801601b4519808300020fac05d871901d90006036810300020f6413c400182060224260800300c200240368101017603b4000814701a9000622983c70aca08cc2ca84830cee109c76a8d2f0f6a00040178c8f194e27b206ac0d500c1040e08183d90201040e04481010982002c03680bb14660fc404a8061010a000c13d80c900da00247e98cff056e0584256843501aa051c8fc83c71b163e6a06ac003054a0022044c06d22b2020e001921b00c30184005806d14650186030806d025a2782030c0890a66020c030828b00da2794001827b0012160c2f2802b13d5018603080bb80da0502030c00900c2016c1f6800307fe1df43c18d070e9a1bd411884fb03ea02ec140853d0ac609342878f9b096a3612030c06107960fb402d806d0012000c06a83ff0f061bd46d48d65192e0e84287926680c30f2c01e853307da0024001827b0b06179402e86c70a2a41d40048583000609ec02e86c700da03540304083811201b44f083cb01061e3c04180ed07fe1df468387830e9a1bd42998009000609ec11884fb03ea02ec29e82810ac6180a076c06d0495020e041811b0ac603b43be8d07017503b60368164810701b452084d107fe1dec3be87830f421c94004806d047e35cc25e8147020215941ec919514320f642b28083054603b2080c06d149103b61b981771bed02ee00180b100110226036808907462912044c06d0012160c0448d130c36279a044c9291fa60fb40368009000609ec2c180890176279c4f5891113ca484c09a805d0a8203b44f183c7056247bc7f783c5084a3622076c9290a1e002481e84c30f061dec3d0879b0202114205dc03d1006047c115408980da27847ff83ed00b600f41e5821518fe404c2758efd06d901b60048089125601b405d408980da02241ee406d80da044c0018103001203b411981ab1a7e0942076c08900da040c00180090226112c076406d8112000c13d81130186040c03680090b060a542f2857d12d605741268fbd1a5229c20aec089000609ec061806d042607fc0048583052a17942c586b310761b1c2d1848d10560d0c35587f10ea601b4001827b00120a542c586c70b0617942d18089042607fc0ae8231105105762e5882f062e0c3c18a830b060220e4416881710620b6c30e91550569044e08180091256040c089800304f602248c341138112000c13d8fad049a000c0048231000607fc0449145021f0f6456741038112000c13d80c900da00242c182950bca369c0894089815e0222076c10307f50226044909b0112002c076806d183203b4036800b1eb235cc5d0408982ba03b4044806d0006002c004827b021e040c84b8c17047e2c6c2be8273059613bc6d1410f8006043c004415d817603b6001827b01da1ea2089c1f3005a413c597410f9a2a040e3bf87010efa1cdc0ff81f081db0024001806d0462160c0f9827b04260f2c02d808907d6168c2be82731aca) (q (ReplayFast.packedGroup 6 0xea015c00318250026015800309f20f64004800b20f2000423d8b9c805700ac001800b00922f745918c2507b641e45d18d73217a2ada024c00b00063044005802b09a2000c81b85650efa341c0308049161201b40588b1e80db0f2c00084f7205901261e58d7309a240dc1ec8d910efa002c0008039097225cc03680d7009101b611884b880c30f64005802b0006018458490bd14d90186015800309a240dc3be87071f1e002c54e894104621edc024402b805600ee001828c805700ac77980008057000c1ec80098f9a0f72001c00100720e9400180091d22200c00480010ae201840628da502d5002601d8061000600246368c61011201b401540898006018401d800918da03b45fb8c61167203148778089191e01743bd92448077000c00083a5007200ec047800300120cd43e6408f800600041d28039011e00ee74888030002410c20a857100c2000c062803b01fe0004268803907fa1df46b6912d1eb6372431b8bc8807700041d283c919ea142c281809500aa066c01c90431d2215c403080c502a2184400180ff082a13441fe877d0f0635b43a6912d1d32090c0a38dc908ea19dc050803b1765028612182bb0c6e2f145808b9503ea094c18190630509023e0048001011e2b9c3b78b4720f235cc5e7408f800601840048001011e1dbc036802b15b9023e0018009066a134403083fd0efa35b40768001074a023c062824d2026022420a805d225a0d046b98bc6811f000c004833509a2018400083a501da0ff4062877d202602246b6841500ba44b436384dd11f2023c1df80a1028e055c25e80bb1f7e065430388bc81772bd41298b60814337244588163178d023e1d2901318fe015469a839b18f602ea001c009011e3114047800918b2061c001808f80020e9402a83e9073610d404a819b01d5000e00080950006002456640618002018404a8101022602840008061001231b4067800100e22ce4630817f03ba02541d28055033600e4105869100620464047820719e22efc5c288b50a6a1f4c09080f1037e136c2a180e10fda043c63741138142018400080bf0012025456b8101874a0f2467a850b0a0615c4821805503360a9c7488039047a054408086112352338c3488289052613fc33484b28143000403080a100e203fc3e6410f85b2150428087ad039e06a43028299064e381c6e78329218d028600080bf159e018400080bf00e2002404a83a500aa066c08790430792105467a8503014229d46e48157029a299c12c8a68814343d43bd80a11591043e000807115ba29e405091b280c300041d2805507d20e6c21a8095033603ac0048c5900c200041d2805507d20e6c21a8009012a066c0758c4481e347947cf82a080c3061c03040eb879205ac0cc903e80c3002400083a500aa0fa41cd8435017e02540cd80611d8e2b32034c2c50251018600083a5017e33d41e48acc801301a403080ff0012160c07581f907fa1df46b68d0701da0314044805d01e21b1c5fc8bf3161e1374352817f117a3fac48640f18b06022402e8001074a404c20a80f11d3a2ff2076c0ed000103c62c18001074a31fc04484f30ee20172075c0eb00c203c463180691676132c00080bf08d62b62078c0f100c2160c00080cf00020e9402a820b0d22023c081c4f30fcd03c62b280eb000202fc03080690b0601541d28ad314e613b40bf90971fe61dec0088c8f22ea3f2c549824d01e21a4471d820b051e15fc081822481e32b4c84b87850e6a000408c808f036613cc0a388f1045a4142075c06900c203c40878001017e03fc2c183a500c6134456f822102fe03ac2bf83fd0ef6323c7e5824d020647f2078c00100c2160c07880cf00020e9402a820b0d22023c27982351a4e23c2087c235043d02fe1d280bf18fe01ec80940eb89a203fc04a8001074a01540cd8063071a082c05f869115be088408c808f02fe03ac0d987330f0103ae2848501028e055c0a68a89153203ac87c834a81e301a403080ff0b0600047a7877d0ef6341c07880ce82070e940e09055077230ea080ccdf04ba393a067c055074a00e40678de281e313442b2800100aa0e941c6820b017e1a4404784f30ee2161c33b80f10bc229f431a8ae081e300041c680bf0aca160c26d8543100e20143fb86a715c1033e1dc8d350b8e0e6a047c055074a35e2030c061188e023c11a821f011f0184000809500062b3a030c0690b06023c0678061046a03c2030c001012a000c062806081e302542b28001074a01541f4839b086e34d40cd8561098213546248c890062310c69785230bc219dc10c40cf811e000404a8003158d023e0c38069011e033c11683d90aca00041f48d350a1e02540018d37206e1e0c3d085ab0d4616b412683a500aa0e6c21b810119ea03c41dd83bd0d8e089c27084bb069e13340c94101874a01541f4839b086a34d40cd84e701ea42741de8225044e337c1818dce81eb0df42fe836c81e3143c2b283d9206e1e0c3d085ad049a1df46b68001074a33d428c83bd082a08948968cdf041613348e18a9a819f0f642b2800107d234d42878095000634dc81b87830f4216ac2d687b70efa341c1d288f109e6146420a86a31ada023c8968001074a33d41de91570cee09342b280d51536033c64285e11529035612684cc819f000454d836b190a08e43728a950a9a470a047c001074a) (ReplayFast.packedGroup 6 0x276000800900f6000c01a801d17cd022e000807b00063e74004809500aa0e946ec84370336017c04d912b05b200ac21a8033006a00741f58d350a4a00e4260915f0466135462486b31ac2421c045870d0e161d3439981af03d20d64343922480570e9401c8cdd005501162dc8d848067000403d809b0ede000c7ce8acb000201ec054809d00060fac69a850f0092168c022877d0f06341c39b874d0dea08c40fa84fb038a446c14382810b1e001c29d835b0cfa40543eb87d90e821d4c12d82b5037a00cc1f140458002002403d809b015202ec268809d00060fac69a85250a1e3e7401a8f4f075a0ebc11881f509f602c43a587b90f761efc02287390f561ccc3cb874f0b72001c29d81c51b0a405430b81730fb21d4c15a8157225e11ba05dc0a90002000c01a807b1f3a026c03a809d012a1dbc1f58d350a4a143c02a83a50336376402f912b086e2b2c16c823103ea13ec3a58ad101763d3c3c1868706d21bd48a0853b0b7a18fc91240bb80f6000404d876f00063e74565809d03ea02a411884fb0e962b4404a8055074a376421b819b00be44ac16c803500ea0fac69a85250a1e0ebc05887b90f7e1a1c1b487ab0e9e14ec140863f049a3f0491240a98002000c01a807b013600743b78ac68143154c21d4075874a00e403a81510a310276000800900f6026c3b78aa0813701a403dc001012a000c04e800b00f6076c04d80a1049e302a050c209013b000400183dd0b42026e00580491631023e1f9818b1d7a3c2a024c08f0092022619580028093027c03480890016012403d81db1815012602480898112023e04f80688113002c1ee808920f235cc5ce40898002002c01c9075181501ee005800917a501b6001800b0afa25ac6054069800600041f58d350a4a3e741d28009006a00e41978e2107960312004c00100e201a40018035166200241ed87cd000600d4000806d1f3a47040348137000501b600580030c9201a60048085000201c400180350472391c8d6908b00460be4034806d074a3e746ec91c1085a00c43e480870e0e1df403d8b37212e08ec32b407b80023e7404287c90062021c3828c8d191e08d41f583db00f612546908f1b179a49bc5e2407b977a05d4097406d80d20004038806d00162c7c0058003235a06fc011803b1c8e098c11c80090002460c1d4820b0bae157c8e18691236236ac08c835906ce0b640909203006233bc0dc406d86460022034c92b001101260058003046a15f44b5807b248500ae17a8fa8801300240018e4700023bcc038802a801300047798009158d00ee11c82ff211500ae53890791521002600180350002002400ecf9d238100261e38001001600ea001c02b003a01240058085000202540048003078e01a408b8c128093000c000803900da0e248e09075009101b60008009000600e40059075156d01262998001003a02540048003078e2adc024808880d3000400480690005007600e802b8056026a00ec0010012018c1b2809d0006000401c83c70012002c036808f07520e0420f84151b3240b4105918307b6028402a8fa903360aec08c8dcf18b22e047c780310e121c1c390877d1d6a085c5dc801d18b902860048c12813b000c000803900120914567409b80120a32047d1c11845022655b85d315c901b60018001001214cc034d1c10519002600583d900060024015806900da160c05490e10d3e0a7426085911286486c4c2406d80d200240158003000200e46d78e9107b22604556920300da3744018900500f7132c606406d873a2f4a034c00900d2000c213802b0b0602a41e3869f048e05b4244899b1dcd01a6004800300560f6403480011b0e260455692030a6101a62c180a9017a36aa015c583015200047488003078e00e41d280551dda193484e90c90ae201b40cd8f5d083e140c4b6868900c2031403d802b1f5231ec8d4810701c1018686485030ae24274748802b1f520a4c147859c80570e9401c802b00c2424408682c50a5a0382030d1a900d2393a004c003001237b40004009801201840018c11011e3f7404484fb1565023e00083c7205a13cc60880898fce2ab203dc3c707d2199c06d83c50ce2026a036c3ed013a200a030c00100060f1c84e90c900f6025401c91c109c641d4062404989c60312004c009182200240018001078e3f7401dcef115590026000800300124702015d0551e66397200ec68506d6059c0d64009800600041e3909d074a01540cd9183003a002401d802b0491002600083c7213a3bb401c83a500aa0aec864841f0336460c6e7850107b20ff43be8707007600c40438009241d00ee00083c70206432200ec00100060f1c84e83a500aa066c05f9183159a0074432802b87d20c72004c48f0472002200ec00104163ea408c83c7213a0e9402a90c9083e066c8c18dcf09e601c44789037045a1e0c3c287a10e6a00742c08ce32352143c2a08451049a089c14c830906b214140db400982ce0c1419940038016000c605800b0056002c1ec87cd0012000401c803b1a9a000c556403b80060004004807109a200ec0fb8a9d156a2acc11885f6807700040fb8001075201c4268872b009e2a744a18ab5206e08c4478877d0f061e142798d6d00de1d3439a902d0a320ee41dd8415225a2a340e383011f3e1a4453f811902ae00cc0748c9d03650026001840d0012))) (q (q (ReplayFast.packedGroup 6 0x1f0c8e282f902e638243e28128800b0014015800903ee00cc0878231079600f403a81f320e208fc093800110fe21a42f285570aa20e0a004c0050056002438f8577048637447b880eb017a049c0008cd91ae605bc74d8129015605240bc886080130014015871f000a00ac01e9183022e15dc1218e991c82051c6d28d73017a0004094800907e2050c756850708b6459a004c0eb096219bc0bc8ec2800b001401982330176159474a91bd0e1a020c2dd8ee509e600740048049078e37a48168001217201d2004c3f100663a5438682330b763b94279870b0f2e1c243908705191a1d348de80830062159403f9183022e0564063804f00720ea419e8519082a002405e80e50252062c0e3830100fa3b040a240e5a47644b2004c3f12306045c0c48129088e3e9403d80092495031e0ac83f100663a54382808500ea03240f98cc7049a3e6405a807b02e6062c1ef8df7025100760198e950e0a323404280eb003a0f1c6f4902d017a049c00080c902aa19bc0cf8808803b03ac042807f0092136c25890a30fee12843fc807b082a03241d38518800b043c00e83f12306045c6e88ead08be00147488142800b00cc024812902a6021403a80c9000a05c40938001101100160f9815302561c24380822f007e031c041800519810076019822f006203ac08780e500723a44304814d02a202f40aa808d0e0a3234337801c82a3460c08b8590829b020c05d807b0a2603ac02484db0962128420a913b048214ac47940e58066043c0429183022e01d406481f301ca05340938001101a0724109414d820237a468c8f610a060eac6db83ed1d59039604280c9006608bc08784db09620832063c8711b7a01ea00ec981025100160f990b903460e3a001c57d000a25ac02480031f1e1c14647801d006630f407280830bda06ec69986f1049a4614094401d80063e3c382857d000a25ac0248159046a49bc05484d3029a19ec094899f1d3e13ec0a88082800b000c075800500ea010c64886de800b03ac00185831f1e05fc3828c8f1e3e01ec1f5801d074a427c02440038006031c0154003822e160c0ca81930afa25ac1f79183005601241e581991d3e359403d8129067a0f840258f511c66020c3898013000a000a0cac5830326027c01580eb046206641f2817f00f63c7c38b879f1bda012426d84b108861c6c251842d0d4635cc11f81950921064e0198ef3005503961f780a90d6602a48c181170afa160c07285d504ca01ea0a8c3bd07760fbc647918304d2175c03d8c930326069a063c075013e1d840638150835b08e48454169903e0ca442f414d888e0564269867b232e1e643c98005191a4782063c3cb02d2031c66b409b829a026a0d5c035021d06a604f8140834f012c1f08c8f0eb63c7c6498173049a118a0cfc1670251067679f8d6482ef42b4664900c82bf17ec8d3414f805e03340a78e250ddd04f60f386c102ee0b3c66640f780aa03142b840d38e423ad2029c0d302be03dc1488301027a425430081c10f960d4c029419b829a21043ca81b483330f2c7ce8de2827f04fc0a28d5503dd064e18384e080a7014c29a413d81a6057c180829112ee0b5c169813c830f05340ac8120828308e41808f9f02be0f0c1488229003e08e40698f9f23960d840af83010786118412f813d212a08a416b8e8e80df05540a040618792460c03740558792460c82183a500aa432420f819b1e0a1a240304185875620420c1c2290b7e088a0c0cf3b0e263d42022c63b008905ee01a862a82ef0f0c1e6416d837e097202cc3f100b1059622982b882c7199c350415d899a0f0c2b541018a1610a4702406f8bfa040200cc02b1bda0064016cd730251006603a8043010205d429487130e2a1c040ae872500de01d40168001017a074c0668149219638c40e183b300310586016804303e639d20aeccd51df63dc20a8c0bd0dfe04a2030c3c7054e3bb40304001800218ba0a0c00123fd04ee0009168826f00044bd4135800226ba097c001158504b60008ac0825300045d2412180022a3a08fc0011589046e0008b70822f00044d6411380022dca087c001185904360008be0820f00044c3410380022aea07fc001186903c60008c3281db000461b40eb800230a2074c00116dd036e0008b7481af00045b640cf80022a0205fc00116ed02f60008b6a8177000461740b180022eaa054c0011861028600089a6813b00044d5409b80022d3204ac0011759022e0008ba6811300045d74083800230aa03dc001180501d60008a3880db000454f406980022afa02fc001164d01260008c26806700045ef402b80022ae2005c1751d5d002621b808280071cdc1f140018002002403a8003006a002c01940098006002402482b28017000c03a83ef000234d42928055074a376421b819b00be3e7403d800b00da002404a803500d244ac16c802b011208bc1ea8c5b0d66011621a868706d21b9c37284ab0089022600080030012012401a826e80f7002c0018009000200d4034807b0ede2b3203dc04f080e2ad2036c0090002000c01a806d003a311203ac009011101a600480490006168c03486408013000403d8003006a026c004803380aa0e946ec8f9d00ea0282004c0330116076c045807b000200cc00480030b4618cc0bd408b800201ec0018f9d006600d400e808b013a310c64483af2435) (ReplayFast.packedGroup 6 0x5e007805100720ea41c0838507720ef401583a91d22012c395803900e2013c0188017020e05647b5870b0e66002c13991411d7e05cc08880251aee2fc403e84d31d9d005e0008e950e161ccc004804b009e09cc8a091511d7e05cc1ab8d7700fa04640ac81b5002d0096359862a802f05640d984c701521acc075400f804a0122003c03501fe3e3c386873b0e9a16ec382822f00fe13ec2f68c8903ea07142c7800f002e06ec1da8569000e446c21c8d59029e0c04045406180de24d202fc04b00e235dc0f182ca80a30004025800900ca00040128009006a012c0388033009206ac02880790c5600ac61e80a880a30004025804f00e20b1c16a82110072009400483f300ce018403b80b909b600cc2588049010606ac01581f50bda08d40ac88a303762314028805e80cf0b5c16882c70e5600e47dc8109228101960c7914080c301cc085405f82e20c9429b4025878e00e41c083a9004a0b44163804b00e200142d082c91c6e06ec0198083035617b4015402580720f1c1c083a91fee012c3958071009e017c169806500c2019c363806b004a1a4c812406b878e427401c838107523fdc1678ccd009e0fcc13b81110b9a0f0c34b848080cf0f1c84e803907020ea47fb805f059e3334025804f00e2162c002827702221712002c04b00e20012030c04b009e017c032806109bd01961f881911d01018602583c7213a00e41c083a91fee017c1678ccd05861cac03886c70d2e0d8c26b805306a60d5c1a7806100ca00941f9905e80cb0b0c16985910b260cb2030c05d0d26142c0eb405f80a6017c1e380a90d2e430c764819680bf0f1c84e803907020ea402586c700e2162c7fb8005006a0fcc23b857d087e114c09e4055a10a04840a480ce80a7012c03891410009012e000805e8077000400480350092043c01580eb046a128200fc1ab001500462be87970e66460c2638e450366105408c823923fa06b401d816d003e40241888010808f0fc40c5821b134900b60118e7c8033000401a8008802b02e40278d1f00110036033808b0292035a005c0010011000e11680ff04660af408140018016012400180bb0002027c00c400b800200ac00a8d73001a01ac1f38067001600b422380cd02ea04c439487171bbe01d2005cef30015005605e800d9b4a35cc035810f001a04a2008c0f901f603448d0400d801a00441f380150019002e6b980471b4a043c094803300d60f9c2b2825300150036223856507ce0604154800d0e5a4782023c06b006602f46b98129019a05d48f08c8b1cc5002e0058011002b005471940439b120954308400b82ea3cec100400180d6011c03a8001241600ca000c047000202f402580810016012486d82048017014c094804700ea00a4021806b07ce054c0054053800206a405e404b821e019402580530106011c03a802921f6379c0948eb100f5014e8de806a809701ac02380810002043c02480bd0aca34e48ed8128808f01ac00080bd0b46011c04f804b00a601ec11a810f00aa01247a3809c80a7045c030809a8097045c00080bd2306014c0878565014201ec77680491a7200c48de81290096020c0c680ea8143000405e8047013e395c04e4053800202f41f38047013e040402a804920ee1c146478c8d1a42014c0944061a306018202ace910106168c02a831300f623dc094409d828204a2023c06b00660004042809f017a027405080c50146043c8e68233008e13cc83b8de90091028e2d185711d2201ec0718082810301d404080eb008632446a940818102026e11a810e810301ac03285a3010a027c04d83c902023c747b080eb2306045c24b83f500f601242118e8b010208b471e81d9018602a426284d90a2a4842040c3e70102354c66787050eb6428c2d28e3e813703ac04181fb005240ea032c0010179012e7b587050f36323c1f38064804b179402e400180060374042809f004a000403a804b00f603dc0b5404b804a000c05d83e7005e012c75881290aee026c3828c8f194e028c06a803281373e844c0804880cb131c221817f0c6a434479a400180ca018c00180dd017600040b0803280cb010c0318025005e037404d87130e2a1c1c3808fa10092000403281fb193e020a04dc0030176021404f8063018200941f38dd7049a026c03180dd1cbe047485b8049024e03ac86d81848137021404f806301820094017815b1f421c2438587010e66397c2bb823d02da43942ef823d0086047403281ed052e0d640dc84d30151009608780030176026c1f385650142027468b8d3908421c140948033191e18d407580c708be045c8c183e704720c04072824d014a324c0b9807b028a4484070802501b208a40c18d89077a142481640e58602460c0ae84cd0f9605cc1e083bd1e3e46f403d8083213a432407a91de818f345c3828c8f02b601d471a8dd702e609340ae409b821e000c06e8085013e028404e80bb1a2e011c01982350136030409380010472203a04dc10f0136000c05d823500920f1c2b28155205a13cc3de409b821e000c0419205017501ae05d8003800606aa030c0610ead019e0ab809a803b0c540e681708013017c05d80050012007408740098012001405d806700f6045c1f682c100d5007677780e6801300147778005017600ac00480e7021d002600280bb00ce01ec038807500923db43828c8d02b2)) (q (ReplayFast.packedGroup 6 0xc401986c706be047440d804b10110076120801d062a0096012808a803b1b1c0a38073063e015492980090ace207c015801c80ab21240b486d910a5013e01581030cf604b201dc0fd19d60202015c001001201d41e38083015e01fc015880900aa116401d402b815e000403f8083001201d4019802b03e62032015c001015e01fc041800900ea20548c18167078e019c2ab855106fe11f404f802b00150046027801081470004004807509b612c443940a180fe0002031c063024901fe031807e80eb018c093406b80c601aa033c06300cd015e02b8074809f013c03a4029877e00a200bc3bf002d027e0038164813701c46b4400d8012003202ac00900a9025e00481e08107002409d407b80f21732026c079009901a60388da080a7001c77e40518012046a023c009022500fe00480da8063002406b402d8012033a013c009017d007e32286e68013002403d907100a6002c000806300fe022a008c08b0015002601990710002018c03f838903e6002403380de8013002c000806300fe01e401680110012006409681030002018c03f808b00e215f40118225012a35a40238173004d002601f80010022018c6f48d19084e41c403f81f30012153c2aa88368013018c03f83c700d2014409780791aca114c0044011806600040f9822f0032020c005801f00620042041c001006608bc3c380828023004405440598136002a028c059076e04b4082805080db07cc019401180221754043404b812e0bb40364005800a05f2018c41d1bb9005600a804a802f005c02540098012012a016c03100950096016804a802300440124047808e012a00ec01d0095027600887da813700440bd405d8022017204cc2c90095025e1a3804a812b012c008859681230aac025408fa43a012a046ced70095022e68f804a810f1f0402540818fde012a03fc011019101f605b804a80f30fcc02540778022162a019c011006501ce00885e680e309cc025406d80220dba035c011041d013e027804a80cf00441094065816a012a030c0a70095017e055804a80b702b40254059802201b202bc0b90095014e02d804a80a307fc7c19108809b453c025404180220b14167836e8057012c8c1847908fe16d416b82d3032d00a60258b55016d004e6d1804a80230104025802b003e01c403a80290296021c3858797002203ac005857d24de25ac054884100910046025802b003e01c403a802900821134005811704d605e40a5901b0fc2021c00980bd0e1a1c2c2be80110e76012411a804d1a3237a404185451a9101060208128809b012c0388075005600a465c4045a2a2012a021d22900861b6436a89008087240c36d890e8083391c005402b80563bbc025403782e2008602583010399006e02580910096006c0c592328037012c22f818b07e201c403a8043006e0084020805b13a2051c0058ddb011e10b400d83ab0bae32f4287802b0052021c382875b072201ea00dc04b008600dc02b805b08be002c047843d0c1617ec67c801b008a0e048498384808b012c021803700ae016c22f800b011e062c1358cf90042006c2eb8381070a0ef46a48547027d010e22f83c70077002c01cc477009500de0258af104d6002a018c2731a3e002405a802300ae3e7c88e402f8c4a0e1a00bc44107860894113802305f2456c05b401588ce051c0c38d5700c1001600286d90da623b2004c2731a3e02d401180571f9e3eac0cb400787e2012a002c8d70d962352001c62702c5000603a804b000e002400280150342012c00a8017006a000420a800301ae044c11984a11f1a03a2001c049006a005c03780030e161e5c0008015082a444c0258f8d01d500560008415022e00dc02480bd02523e842239257005e0052001c04b00623e8400140378096005c395800119f602f40d580eb025208cc6504005800a01d2004c00b00ea0024015400780ea012c00392310055009e090819b023d001e03a804b009e00dc6968001000e08b42118429001609cc6d0830322a2010a003c00700ea012c02780371a5a000420a8071084e108c214800b009200cc25881ab022e056483b8c3d208e15e4382870b015204a46468797088e11cc33b805302e63ec4099801305f217b404c80831c0e146c08a4007801601d40258001082a109c01c9047000e04d409b84472031001e01c80750002012c2148423084e0fcc042804f006e34b40388579000e381c22e8d7b0d720ddc0598027058a048c01d807d19ba013405585cd03aa172492580450b15013616384bf22e212ec079804509c1009e02582730002012c02780371a5a381c6bd83770d7210a4211857922560fcc03885970b9a0164026852119da0794077807c800f01d4000804b0852013c01b8d2d084615e401c912b07e6070401380d12282001c76b82750a4e34d4278805f03d5001e03a804b009e00dc01a8001084e00e482381c1004e45040b980cb082a01c401d8273000e33f480c80b1012a0ed46444007821a001c078403b87521f4a01cc0750002109c0428415007500c60469077005e035a00bc04b00e200ca00acfaf0e120694069400f898e19bc0bc80968013168402540018002012c00a8001001200ac025800f002e01c4019815902561c3437a81ab006207d404140318072020c025804f0afa4504139807109f617b40dd853d004e356428782cb0271) (ReplayFast.packedGroup 5 0x30056002400780190002006c0028103023e028400a8010800b002c0158005000635cc006800f047e12f41e580530036001c0488071002601a401c8045004606fc0e0830d0632116c03e808d0c2205cc25384af03621cc43928017003e022200dc08300010066000808300560024037800f010a01fc00c8011804205c40084019800602a2008c0051036003c047800910120da4031400f803200ac000800f0066020c03381f30145003e001805d0016175405440058056012400d8005001e016400e400f8002004403f8d7302520004002800f01d5006e0158003000a0004008807f1ae603b40138089001e3142002c0030152001400d801d800201440fd801100fe00640238033047e0024041807500ce08c4434401b80660004008807f047e002408e800b00ea01c40f9806710d609fc4344011a4a600ac00080090016020c03a8011006e006c04b8808802300ac004800100ea020c26d84b11025001604d800a8007002c000800300560014363803502be01e401f8d7307960672001c02b000e001400886c700fe00641e5803d02c6000c01740058d8e0074020800505d601ac012401d800a1b1c014802d0ab2155c00e8042805300a4016c005002200fc033805680530014363802d05e615440148042805b004463f80a080531b1c00ec02b09c10016012800900da0074002808300ea21ec43c86d710dd007600e8025002200b403f84bd061a012a012c02500210076008801d004b015c01f401d80561b1c27086c7013a0bb41728005003a020c00880251126221c44881cb0d9221f444a8093111d0096008805f004a226c44286cf1132227c049888304fa00ca012c0110d961b5444b889d1112024c0e58880803b1b1c04e82ed000a020c43d88730daa21e2002c6c70062009401580110062016c01986c7005200fc26e8057079600740f9800480530044018805f00c21b1c005800100fe0f2c01c857d02ee12bc014854900f500c63638031007633ac025c081001500fe0508010807700c4363800b00761aec0bb83cb0072024404c8fe50c8e407a01dc071012900c6363800b010e01342a48076805b004411f807e804b0bbc04e401d80761452008c0110016004c011808a8023007470a802d003a207c1168011005a00944e1870b0e66090401880330d8e01cc03c807100ca05cc0da40258482013c016801d0d8e00fc0128317104100fe039881e805b00c401f8157005900fe015809700620904008822d02b6354c023870d0cf616ec8ab803f06020092018c0190056007400486c71c2a040c018807300de207a018c02b003a3854081800900de00ac03c8011003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27511 : (runProg 6 (evenMask 217) (s27511,get4 s27511 0) p27511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h36 h38 h44 h56 h80 h82 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4287,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,Z6755,Z1021,Z1021⟩,⟨(R u57 Z2067 57),Z7685,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4963,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6909 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2376,(R Z3181 u30 30)⟩,⟨⟨Z511,(R Z5747 u56 56),Z511,Z511⟩,⟨(R u94 (R u85 Z1481 85) 94),Z7063,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u98 Z2570 98),Z3353⟩,⟨⟨Z739,Z6272,Z739,Z739⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z7276 u44 44) u108 108),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u101 (R u85 Z2746 85) 101),Z3692⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4766 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1079 85),Z6776,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2150,Z7790,Z2150,Z2150⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z322 u8 8),Z5066,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6975 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2404,Z3205⟩,⟨⟨Z593,Z5983,Z593,Z593⟩,⟨(R u94 Z1541 94),Z7142,(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2627,Z3415⟩,⟨⟨(R u16 Z781 16),Z6584,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1817 u97 97),Z7366,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2805,Z3756⟩⟩,⟨⟨⟨Z88,(R Z4819 u8 8),Z88,Z88⟩,⟨(R u94 (R u85 Z1130 85) 94),(R (R Z6863 u44 44) u108 108),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨Z2276,(R (R Z7818 u44 44) u108 108),Z2276,Z2276⟩,Z3067⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5314,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1378 91),(R Z7013 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2435,Z3260⟩,⟨⟨(R Z668 u69 69),Z6065,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1570 27),Z7166,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2674,Z3536⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6638 u44 44) u108 108),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1896 101),Z7386,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2850,Z3818⟩⟩,⟨⟨⟨Z139,Z4904,Z139,Z139⟩,⟨(R u85 Z1177 85),Z6879,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2320 101),Z7834,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3123 57)⟩,⟨⟨Z472,Z5400,Z472,Z472⟩,⟨(R u27 Z1400 27),Z7030,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3307⟩,⟨⟨Z704,Z6160,Z704,Z704⟩,⟨(R u94 Z1634 94),Z7235,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2699,Z3579⟩,⟨⟨(R u91 Z967 91),(R (R Z6724 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1971 37),(R Z7661 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2903,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4733 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1033,Z6759,Z1033,Z1033⟩,⟨(R u121 Z2093 121),(R Z7774 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4988,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1233,Z6915,Z1233,Z1233⟩,Z2380,Z3192⟩,⟨⟨(R u91 Z544 91),(R Z5847 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1493 85),Z7109,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u98 Z2581 98),Z3375⟩,⟨⟨Z764,(R (R Z6465 u44 44) u108 108),Z764,Z764⟩,⟨Z1765,Z7285,Z1765,Z1765⟩,(R (R Z2776 u38 38) u56 56),Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4784 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6822 u44 44) u108 108),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u98 Z2163 98),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z2980 121)⟩,⟨⟨Z332,Z5099,Z332,Z332⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6979,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2414,Z3234⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z6001 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u94 Z1546 94),(R Z7148 u104 104),(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2639,Z3446⟩,⟨⟨(R u16 Z789 16),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u98 Z1860 98),(R Z7372 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2824,Z3792⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4855 u8 8) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,(R (R Z6867 u44 44) u108 108),Z1137,Z1137⟩,⟨(R u37 Z2287 37),(R (R Z7822 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3096⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5325,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1383 91),(R (R Z7017 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2443,Z3265⟩,⟨⟨(R u16 Z672 16),(R (R Z6074 u44 44) u108 108),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1585 91),Z7176,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2678,Z3545⟩,⟨⟨(R u18 Z892 18),(R (R Z6648 u44 44) u108 108),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7390,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2856,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4937,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1183,Z6885,Z1183,Z1183⟩,⟨Z2332,Z7838,Z2332,Z2332⟩,(R u121 Z3138 121)⟩,⟨⟨Z481,(R Z5413 u56 56),Z481,Z481⟩,⟨(R u91 Z1423 91),Z7037,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2519 121),Z3314⟩,⟨⟨(R u94 Z714 94),(R Z6204 u104 104),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1645 94),Z7260,(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u37 Z2708 37),Z3613⟩,⟨⟨(R u91 Z982 91),Z6728,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),(R (R Z7668 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2910 u104 104),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4741 u8 8) u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1037 u82 82),Z6763,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u121 Z2106 121),(R (R Z7779 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2945 121)⟩,⟨⟨Z288,Z5039,Z288,Z288⟩,⟨Z1243,(R (R Z6925 u44 44) u108 108),Z1243,Z1243⟩,Z2388,(R u94 Z3197 94)⟩,⟨⟨(R u91 Z554 91),Z5954,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1532 94),Z7114,(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2597,Z3382⟩,⟨⟨Z770,Z6472,Z770,Z770⟩,⟨(R Z1789 u36 36),(R (R Z7336 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2784,Z3739⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4788 u8 8),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1108 18),(R Z6848 u104 104),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R Z2193 u44 44),(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z348 u69 69),(R Z5174 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1307,Z7004,Z1307,Z1307⟩,Z2427,Z3241⟩,⟨⟨Z640,Z6008,Z640,Z640⟩,⟨(R u94 Z1550 94),(R (R Z7155 u44 44) u108 108),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2645,Z3470⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z6616 u104 104),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 Z1881 37),(R (R Z7377 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2831 u56 56),Z3805⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4884 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1156,Z6871,Z1156,Z1156⟩,⟨Z2299,(R (R Z7826 u44 44) u108 108),Z2299,Z2299⟩,(R Z3103 u108 108)⟩,⟨⟨(R u65 Z434 65),Z5366,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R (R Z7021 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u16 Z2450 16),Z3271⟩,⟨⟨Z678,Z6087,Z678,Z678⟩,⟨(R u91 Z1592 91),Z7182,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2686,Z3563⟩,⟨⟨(R u18 Z901 18),Z6676,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u101 Z1941 101),(R Z7652 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2887,Z3840⟩⟩,⟨⟨⟨Z183,(R Z4942 u36 36),Z183,Z183⟩,⟨(R u85 Z1188 85),(R (R Z6894 u44 44) u108 108),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2353 u38 38),Z7846,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z498,Z5487,Z498,Z498⟩,⟨(R u91 Z1428 91),Z7047,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2537 u97 97),Z3319⟩,⟨⟨(R Z719 u80 80),Z6248,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7268 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 Z2729 101),Z3649⟩,⟨⟨(R u18 Z1000 18),Z6736,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1999 101),(R (R Z7672 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2928 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4753 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1069 85),(R (R Z6772 u44 44) u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2136,Z7783,Z2136,Z2136⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z296 u69 69),(R Z5052 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1249,Z6930,Z1249,Z1249⟩,Z2395,Z3201⟩,⟨⟨Z565,Z5965,Z565,Z565⟩,⟨(R u94 Z1536 94),(R (R Z7138 u44 44) u108 108),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2618,Z3388⟩,⟨⟨(R Z774 u80 80),(R (R Z6574 u44 44) u108 108),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1812 u97 97),Z7341,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2801,Z3749⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4797 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R Z2217 u108 108),(R Z7808 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z380,(R Z5218 u56 56),Z380,Z380⟩,⟨(R u94 Z1352 94),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2431,Z3251⟩,⟨⟨Z656,Z6032,Z656,Z656⟩,⟨(R u27 Z1558 27),Z7160,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2668 u36 36) u56 56),Z3491⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z6632 u44 44) u108 108),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1889 101),(R (R Z7381 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2839,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4888 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),Z6875,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2311 101),(R (R Z7830 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z450 65),(R Z5375 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z7025,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2482 u104 104) u108 108),Z3280⟩,⟨⟨(R u16 Z686 16),Z6124,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1606,Z7186,Z1606,Z1606⟩,Z2693,Z3570⟩,⟨⟨(R u18 Z909 18),Z6713,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 Z1961 37),Z7656,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2894,Z3859⟩⟩,⟨⟨⟨Z189,Z4949,Z189,Z189⟩,⟨Z1199,Z6898,Z1199,Z1199⟩,Z2362,Z3166⟩,⟨⟨Z507,(R Z5568 u56 56),Z507,Z507⟩,⟨Z1447,Z7056,Z1447,Z1447⟩,Z2552,Z3339⟩,⟨⟨(R u16 Z728 16),(R Z6262 u104 104),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u98 Z1752 98),(R (R Z7272 u44 44) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u101 Z2738 101),Z3670⟩,⟨⟨(R u18 Z1004 18),Z6744,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7676,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2932 121),(R Z4023 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4539 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1022,(R Z6756 u104 104),Z1022,Z1022⟩,⟨(R u57 Z2070 57),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4964,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6910 u44 44) u108 108),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2377,Z3186⟩,⟨⟨(R u27 Z518 27),(R Z5748 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z7065,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u98 Z2573 98),Z3359⟩,⟨⟨Z742,Z6282,Z742,Z742⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7279,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2753,Z3694⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4768 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6777,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u98 Z2152 98),Z7792,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z323 u8 8),Z5081,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6976,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2406,Z3211⟩,⟨⟨Z605,Z5984,Z605,Z605⟩,⟨(R u94 Z1542 94),Z7143,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2630,Z3441⟩,⟨⟨(R u16 Z783 16),Z6588,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u98 Z1847 98),Z7368,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2806,Z3757⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4834 u8 8) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1131 85),(R (R Z6864 u44 44) u108 108),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z2278 37),(R (R Z7819 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z402 u104 104),Z5316,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1379 91),(R Z7014 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2437,Z3262⟩,⟨⟨(R Z669 u69 69),Z6068,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1571 27),Z7167,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2675,Z3538⟩,⟨⟨(R u18 Z885 18),(R (R Z6642 u44 44) u108 108),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u101 Z1901 101),Z7387,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2853,Z3823⟩⟩,⟨⟨⟨Z141,Z4914,Z141,Z141⟩,⟨(R u85 Z1178 85),Z6881,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2322 101),Z7835,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z475,Z5401,Z475,Z475⟩,⟨(R u27 Z1401 27),Z7031,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2490 57),Z3311⟩,⟨⟨(R u94 Z705 94),Z6171,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1636 94),(R Z7257 u104 104),(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2700,Z3589⟩,⟨⟨(R u91 Z971 91),Z6725,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),(R Z7662 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2906 u104 104),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4734 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1034,Z6760,Z1034,Z1034⟩,⟨(R u121 Z2096 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5008 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1235,Z6920,Z1235,Z1235⟩,Z2381,(R u94 Z3193 94)⟩,⟨⟨(R u91 Z546 91),(R Z5848 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1528 94),(R Z7110 u104 104),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u98 Z2584 98),Z3376⟩,⟨⟨Z765,(R (R Z6466 u44 44) u108 108),Z765,Z765⟩,⟨(R Z1786 u36 36),Z7286,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z2777 u38 38) u56 56),Z3721⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4785 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6823,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2166 u108 108),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z334,Z5108,Z334,Z334⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6980,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2415,Z3236⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6002 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u94 Z1547 94),(R (R Z7152 u44 44) u108 108),(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2641,Z3447⟩,⟨⟨(R u16 Z790 16),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7373 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2827 u56 56),Z3795⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4861 u8 8) u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1141 94),(R (R Z6868 u44 44) u108 108),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z2290 37),(R (R Z7823 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z406,Z5326,Z406,Z406⟩,⟨(R u91 Z1384 91),(R (R Z7018 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u16 Z2444 16),Z3267⟩,⟨⟨(R u16 Z673 16),(R (R Z6075 u44 44) u108 108),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1586 91),Z7179,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2680,Z3546⟩,⟨⟨(R u18 Z894 18),Z6654,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7393,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z2857,Z3833⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4938,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1184,Z6889,Z1184,Z1184⟩,⟨Z2348,Z7839,Z2348,Z2348⟩,(R u121 Z3142 121)⟩,⟨⟨Z484,Z5415,Z484,Z484⟩,⟨(R u91 Z1425 91),Z7041,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2523 121),Z3315⟩,⟨⟨Z715,(R (R Z6206 u44 44) u108 108),Z715,Z715⟩,⟨(R u94 Z1647 94),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u37 Z2712 37),Z3620⟩,⟨⟨Z985,Z6729,Z985,Z985⟩,⟨(R u101 Z1996 101),(R (R Z7669 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2911 u104 104),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4744 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1038 u82 82),Z6767,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z2112 u97 97),(R (R Z7780 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2947 57)⟩,⟨⟨Z289,Z5040,Z289,Z289⟩,⟨Z1246,Z6926,Z1246,Z1246⟩,Z2389,Z3198⟩,⟨⟨(R u91 Z555 91),Z5956,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1533 94),Z7115,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2600,Z3384⟩,⟨⟨(R Z771 u80 80),Z6476,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1791,Z7337,Z1791,Z1791⟩,Z2792,Z3742⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4789 u8 8) u36 36),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1111,(R (R Z6849 u44 44) u108 108),Z1111,Z1111⟩,⟨Z2196,(R Z7804 u104 104),Z2196,Z2196⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z349 u69 69),Z5177,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u18 Z1321 18),Z7005,(R u18 Z1321 18),(R u18 Z1321 18)⟩,Z2428,Z3245⟩,⟨⟨Z642,Z6013,Z642,Z642⟩,⟨(R u94 Z1551 94),(R (R Z7156 u44 44) u108 108),(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2647,Z3472⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z6618 u104 104),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 Z1882 37),(R (R Z7378 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2834,Z3809⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4885 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z6872,Z1158,Z1158⟩,⟨(R u101 Z2304 101),(R (R Z7827 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3105⟩,⟨⟨(R u65 Z437 65),(R Z5369 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1389 91),Z7022,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u16 Z2451 16),Z3274⟩,⟨⟨Z680,Z6094,Z680,Z680⟩,⟨(R u91 Z1596 91),Z7183,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2688,Z3564⟩,⟨⟨(R u18 Z905 18),Z6684,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1958,(R (R Z7653 u44 44) u108 108),Z1958,Z1958⟩,Z2889,Z3841⟩⟩,⟨⟨⟨Z185,Z4945,Z185,Z185⟩,⟨(R u85 Z1190 85),Z6895,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2354 u38 38),Z7847,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z500,Z5489,Z500,Z500⟩,⟨(R u91 Z1429 91),Z7049,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2541,Z3321⟩,⟨⟨Z724,Z6257,Z724,Z724⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7269 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u101 Z2732 101),Z3661⟩,⟨⟨(R u18 Z1001 18),(R (R Z6741 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z2000 101),Z7673,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2929 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4757 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1070 85),Z6773,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2138 u34 34) u44 44),Z7786,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z297 u69 69),Z5054,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1250,Z6931,Z1250,Z1250⟩,Z2398,(R u94 Z3202 94)⟩,⟨⟨(R u16 Z570 16),Z5967,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u94 Z1537 94),Z7139,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2621,Z3390⟩,⟨⟨(R Z775 u80 80),(R (R Z6576 u44 44) u108 108),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1813 u97 97),(R Z7362 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2802,Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4798 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1124 85),(R Z6858 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2219 u108 108),(R Z7810 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z382,Z5221,Z382,Z382⟩,⟨(R Z1357 u82 82),(R Z7010 u104 104),(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2432,Z3257⟩,⟨⟨Z660,Z6034,Z660,Z660⟩,⟨(R u27 Z1560 27),Z7161,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2669 u56 56),Z3495⟩,⟨⟨Z830,(R (R Z6633 u44 44) u108 108),Z830,Z830⟩,⟨(R u101 Z1891 101),Z7383,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2840,Z3814⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4890 u8 8) u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1174 u21 21),Z6876,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2313 101),(R (R Z7831 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z455,(R Z5377 u36 36),Z455,Z455⟩,⟨(R u27 Z1395 27),Z7027,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3283⟩,⟨⟨Z689,(R (R Z6142 u44 44) u108 108),Z689,Z689⟩,⟨(R u16 Z1614 16),(R (R Z7231 u44 44) u108 108),(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2696,Z3572⟩,⟨⟨(R u27 Z945 27),Z6715,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1962 37),Z7657,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2896,Z3860⟩⟩,⟨⟨⟨Z190,Z4950,Z190,Z190⟩,⟨Z1201,Z6899,Z1201,Z1201⟩,Z2366,Z3172⟩,⟨⟨Z508,(R Z5634 u56 56),Z508,Z508⟩,⟨(R (R Z1468 u21 21) u30 30),Z7059,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,(R u18 Z2554 18),Z3341⟩,⟨⟨(R u16 Z729 16),(R Z6264 u104 104),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u98 Z1754 98),(R (R Z7273 u44 44) u108 108),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u101 Z2740 101),Z3689⟩,⟨⟨(R u18 Z1005 18),Z6746,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7678,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2933 121),(R (R Z4035 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4657 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R (R Z6757 u44 44) u108 108),Z1025,Z1025⟩,⟨(R u57 Z2076 57),(R Z7770 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2938 121)⟩,⟨⟨Z247,Z4977,Z247,Z247⟩,⟨(R (R Z1226 u8 8) u56 56),Z6913,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2378,Z3187⟩,⟨⟨(R u27 Z531 27),(R (R Z5770 u36 36) u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1483 94),Z7066,(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2578,Z3372⟩,⟨⟨Z744,Z6460,Z744,Z744⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7280,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2762,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4777 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6820,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u98 Z2160 98),Z7794,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z324 u8 8),(R Z5084 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6977,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2407,Z3219⟩,⟨⟨(R Z612 u80 80),Z5994,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u94 Z1543 94),Z7144,(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2632,Z3443⟩,⟨⟨(R u16 Z784 16),Z6592,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u98 Z1848 98),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2819,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4842 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1135 94),(R (R Z6865 u44 44) u108 108),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z2281 37),(R (R Z7820 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3091⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5320,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u91 Z1380 91),(R Z7015 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2438,Z3263⟩,⟨⟨(R Z670 u69 69),(R Z6070 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1572 27),Z7169,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2676,Z3539⟩,⟨⟨(R u18 Z887 18),(R (R Z6644 u44 44) u108 108),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7388,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2854,Z3824⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4917 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,Z6883,Z1180,Z1180⟩,⟨Z2325,Z7836,Z2325,Z2325⟩,(R u121 Z3136 121)⟩,⟨⟨Z478,Z5402,Z478,Z478⟩,⟨(R u91 Z1421 91),Z7032,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2499 57),Z3312⟩,⟨⟨Z706,Z6172,Z706,Z706⟩,⟨Z1641,(R (R Z7258 u44 44) u108 108),Z1641,Z1641⟩,(R u37 Z2703 37),Z3593⟩,⟨⟨(R u91 Z977 91),Z6726,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),(R Z7663 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2908 u104 104),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4735 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1035,Z6761,Z1035,Z1035⟩,⟨(R u121 Z2100 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z272 u38 38),(R (R Z5017 u36 36) u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1237,Z6923,Z1237,Z1237⟩,Z2382,(R u94 Z3194 94)⟩,⟨⟨(R u91 Z548 91),(R Z5849 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1529 94),(R (R Z7111 u44 44) u108 108),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R Z2589 u82 82),Z3378⟩,⟨⟨Z766,(R (R Z6467 u44 44) u108 108),Z766,Z766⟩,⟨(R Z1787 u36 36),Z7290,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2778 u38 38),Z3722⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4786 u8 8),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1095,Z6824,Z1095,Z1095⟩,⟨Z2170,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2170,Z2170⟩,(R u121 Z2982 121)⟩,⟨⟨Z335,(R Z5168 u56 56),Z335,Z335⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7002 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2421,Z3239⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z6003 u44 44) u108 108),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u94 Z1548 94),(R (R Z7153 u44 44) u108 108),(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2642,Z3449⟩,⟨⟨(R u16 Z793 16),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 Z1879 37),(R Z7374 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2829 u56 56),Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z6869,Z1148,Z1148⟩,⟨(R u37 Z2291 37),(R (R Z7824 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3100⟩,⟨⟨(R u1 Z411 1),(R Z5348 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1385 91),(R (R Z7019 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u16 Z2445 16),Z3268⟩,⟨⟨(R u16 Z675 16),(R (R Z6076 u44 44) u108 108),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1590 91),(R Z7180 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2682,Z3550⟩,⟨⟨(R u18 Z898 18),Z6660,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1939 101),Z7394,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2858,Z3837⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4939,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1186 85),Z6892,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2350 u38 38),Z7840,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z485,Z5417,Z485,Z485⟩,⟨(R u91 Z1426 91),Z7044,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2525 121),Z3316⟩,⟨⟨(R u94 Z716 94),Z6210,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1650,(R Z7266 u104 104),Z1650,Z1650⟩,(R u37 Z2714 37),Z3642⟩,⟨⟨Z989,Z6731,Z989,Z989⟩,⟨(R u101 Z1997 101),(R (R Z7670 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2924 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4747 u8 8) u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1039 u82 82),Z6770,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2117,(R (R Z7781 u44 44) u108 108),Z2117,Z2117⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z294 u69 69),Z5041,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1247,Z6928,Z1247,Z1247⟩,Z2392,(R u94 Z3199 94)⟩,⟨⟨(R u91 Z557 91),Z5962,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1534 94),Z7116,(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2604,Z3385⟩,⟨⟨(R Z772 u80 80),Z6480,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1799,Z7338,Z1799,Z1799⟩,Z2795,Z3743⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4792 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1114 18),Z6850,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2207,(R Z7805 u104 104),Z2207,Z2207⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z350 u69 69),Z5214,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1330 u30 30),Z7006,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2429,Z3246⟩,⟨⟨Z643,Z6015,Z643,Z643⟩,⟨(R u94 Z1552 94),(R (R Z7157 u44 44) u108 108),(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2649,Z3475⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z6620 u104 104),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 Z1885 37),(R (R Z7379 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2836,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4886 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,Z6873,Z1168,Z1168⟩,⟨(R u101 Z2307 101),(R (R Z7828 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z441 65),Z5371,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),Z7023,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u16 Z2455 16),Z3276⟩,⟨⟨(R u16 Z682 16),Z6096,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1597 91),Z7184,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2689,Z3566⟩,⟨⟨(R u18 Z906 18),Z6688,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u37 Z1959 37),Z7654,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2890,Z3854⟩⟩,⟨⟨⟨Z186,Z4946,Z186,Z186⟩,⟨Z1193,Z6896,Z1193,Z1193⟩,⟨(R Z2355 u38 38),Z7848,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3155⟩,⟨⟨Z501,(R Z5490 u56 56),Z501,Z501⟩,⟨(R u91 Z1430 91),Z7050,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2542,Z3326⟩,⟨⟨(R u16 Z726 16),Z6258,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7270 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 Z2734 101),Z3663⟩,⟨⟨(R u18 Z1002 18),Z6742,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R Z2009 u104 104),Z7674,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2930 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4761 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1072 85),Z6774,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z2140 u44 44),Z7787,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z298 u69 69),Z5055,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1251,Z6973,Z1251,Z1251⟩,Z2401,(R u94 Z3203 94)⟩,⟨⟨(R u16 Z576 16),Z5968,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u94 Z1539 94),Z7140,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2623,Z3412⟩,⟨⟨(R u16 Z778 16),Z6580,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1814 u97 97),(R (R Z7363 u44 44) u108 108),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2803,Z3752⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4806 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1125 85),(R Z6859 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2220 u108 108),(R Z7812 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z385,(R Z5294 u56 56),Z385,Z385⟩,⟨(R u27 Z1363 27),(R Z7011 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2433,Z3258⟩,⟨⟨(R Z665 u69 69),Z6040,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1565 27),Z7163,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2670 u36 36) u56 56),Z3527⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R (R Z6635 u44 44) u108 108),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u101 Z1892 101),Z7384,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2841,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4898 u8 8) u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1175 85),Z6877,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2316 101),(R (R Z7832 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z459,(R Z5386 u56 56),Z459,Z459⟩,⟨(R u27 Z1398 27),Z7028,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2485 u80 80) u104 104),Z3299⟩,⟨⟨Z702,(R (R Z6144 u44 44) u108 108),Z702,Z702⟩,⟨(R u16 Z1623 16),Z7232,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2697,Z3575⟩,⟨⟨(R u27 Z954 27),Z6719,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1969 37),Z7658,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2898,Z3861⟩⟩,⟨⟨⟨Z191,Z4959,Z191,Z191⟩,⟨Z1202,Z6900,Z1202,Z1202⟩,Z2368,Z3175⟩,⟨⟨Z509,(R Z5689 u56 56),Z509,Z509⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z7061 u44 44) u108 108),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u18 Z2559 18),Z3351⟩,⟨⟨(R u16 Z732 16),(R (R Z6266 u44 44) u108 108),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u98 Z1755 98),(R (R Z7274 u44 44) u108 108),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u101 (R u85 Z2742 85) 101),Z3690⟩,⟨⟨Z1007,Z6748,Z1007,Z1007⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7680,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2934 121),(R Z4105 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4659 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z6758,Z1032,Z1032⟩,⟨(R u57 Z2083 57),(R Z7771 u104 104),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4984,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6914,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2379,(R u94 Z3188 94)⟩,⟨⟨(R u91 Z541 91),Z5846,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1487 85),Z7067,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u98 Z2579 98),Z3373⟩,⟨⟨Z761,(R Z6464 u104 104),Z761,Z761⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7284,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R (R Z2774 u38 38) u56 56),Z3713⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4780 u8 8) u56 56),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6821 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u98 Z2161 98),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z2978 121)⟩,⟨⟨Z331,Z5097,Z331,Z331⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6978,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2412,Z3233⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z6000 u104 104),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u94 Z1544 94),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2633,Z3445⟩,⟨⟨(R u16 Z787 16),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1854,(R Z7371 u104 104),Z1854,Z1854⟩,Z2821,Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4845 u8 8) u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 Z1136 94),(R (R Z6866 u44 44) u108 108),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z2285 37),(R (R Z7821 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3093⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z5323 u56 56),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u91 Z1381 91),(R (R Z7016 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u16 Z2439 16),Z3264⟩,⟨⟨Z671,(R (R Z6073 u44 44) u108 108),Z671,Z671⟩,⟨(R u91 Z1584 91),Z7170,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2677,Z3540⟩,⟨⟨(R u18 Z888 18),(R (R Z6646 u44 44) u108 108),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7389,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2855,Z3825⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4933 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1182,Z6884,Z1182,Z1182⟩,⟨Z2329,Z7837,Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨Z480,(R Z5412 u56 56),Z480,Z480⟩,⟨(R u91 Z1422 91),Z7034,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2516 121),Z3313⟩,⟨⟨(R u94 Z707 94),Z6200,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1643 94),Z7259,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u37 Z2706 37),Z3596⟩,⟨⟨(R u91 Z980 91),Z6727,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R (R Z7667 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2909 u104 104),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4736 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1036 u82 82),Z6762,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u121 Z2102 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2944 121)⟩,⟨⟨Z287,(R Z5038 u56 56),Z287,Z287⟩,⟨Z1239,(R Z6924 u104 104),Z1239,Z1239⟩,Z2386,Z3195⟩,⟨⟨(R u91 Z550 91),(R Z5869 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1531 94),Z7112,(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2594,Z3380⟩,⟨⟨Z768,(R (R Z6468 u44 44) u108 108),Z768,Z768⟩,⟨(R Z1788 u36 36),Z7334,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2779 u38 38) u56 56),Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4787 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1107 18),Z6826,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2181,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2181,Z2181⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z347 u69 69),Z5173,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7003,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2424,Z3240⟩,⟨⟨Z639,Z6006,Z639,Z639⟩,⟨(R u94 Z1549 94),(R (R Z7154 u44 44) u108 108),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2644,Z3469⟩,⟨⟨(R u16 Z796 16),(R Z6608 u104 104),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 Z1880 37),(R Z7376 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2830 u56 56),Z3803⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4876 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z6870,Z1154,Z1154⟩,⟨(R u37 Z2294 37),(R (R Z7825 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u1 Z415 1),Z5356,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1387 91),(R (R Z7020 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2449,Z3270⟩,⟨⟨Z676,Z6085,Z676,Z676⟩,⟨(R u91 Z1591 91),(R (R Z7181 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2685,Z3551⟩,⟨⟨(R u18 Z899 18),Z6672,(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u101 Z1940 101),Z7395,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2886,Z3839⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4941,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1187 85),(R Z6893 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2351 u38 38),Z7841,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z489,Z5481,Z489,Z489⟩,⟨(R u91 Z1427 91),(R (R Z7046 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2529 121),Z3317⟩,⟨⟨(R u94 Z717 94),Z6232,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1657 u80 80),(R Z7267 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2722 u21 21),Z3645⟩,⟨⟨(R u18 Z992 18),Z6732,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1998 101),(R (R Z7671 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2926 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4752 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1041 u82 82),(R Z6771 u104 104),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2124,Z7782,Z2124,Z2124⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z295 u69 69),(R Z5051 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1248,Z6929,Z1248,Z1248⟩,Z2394,(R u94 Z3200 94)⟩,⟨⟨(R u91 Z558 91),Z5964,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1535 94),(R Z7137 u104 104),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2616,Z3386⟩,⟨⟨(R Z773 u80 80),(R Z6570 u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1811,Z7339,Z1811,Z1811⟩,Z2800,Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4795 u8 8) u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1119 u21 21) u30 30),Z6851,(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨Z2214,(R Z7807 u104 104),Z2214,Z2214⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z352 u69 69),Z5215,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u94 Z1345 94),Z7007,(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2430,Z3247⟩,⟨⟨Z654,Z6022,Z654,Z654⟩,⟨Z1553,Z7159,Z1553,Z1553⟩,Z2651,Z3489⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z6630 u44 44) u108 108),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7380 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2837,Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4887 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u21 21),Z6874,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2310 101),(R (R Z7829 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z443 65),Z5372,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),Z7024,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2464,Z3277⟩,⟨⟨(R u16 Z684 16),Z6108,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1598 91),Z7185,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2692,Z3569⟩,⟨⟨(R u18 Z907 18),Z6692,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u37 Z1960 37),Z7655,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2892,Z3858⟩⟩,⟨⟨⟨Z188,(R Z4948 u56 56),Z188,Z188⟩,⟨Z1194,Z6897,Z1194,Z1194⟩,Z2356,Z3158⟩,⟨⟨Z506,Z5493,Z506,Z506⟩,⟨Z1446,Z7051,Z1446,Z1446⟩,(R u18 Z2548 18),Z3333⟩,⟨⟨(R u16 Z727 16),Z6260,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u98 Z1749 98),(R Z7271 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u101 (R u85 Z2736 85) 101),Z3666⟩,⟨⟨(R u18 Z1003 18),Z6743,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7675,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2931 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4764 u8 8) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1073 85),Z6775,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u98 Z2148 98),Z7789,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2973 121)⟩,⟨⟨Z300,Z5056,Z300,Z300⟩,⟨Z1254,(R Z6974 u104 104),Z1254,Z1254⟩,Z2403,(R u94 Z3204 94)⟩,⟨⟨(R u16 Z582 16),Z5981,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u94 Z1540 94),Z7141,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2626,Z3413⟩,⟨⟨(R u16 Z780 16),Z6582,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1815 u97 97),Z7365,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2804,Z3754⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4809 u8 8) u56 56),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z6860 u104 104),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R Z2221 u108 108),(R Z7813 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3052⟩,⟨⟨Z391,Z5313,Z391,Z391⟩,⟨(R u27 Z1377 27),(R Z7012 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2434,Z3259⟩,⟨⟨(R Z666 u69 69),Z6056,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1566 27),Z7165,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2673 u36 36) u56 56),Z3530⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6636 u44 44) u108 108),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1895 101),Z7385,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2845,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4899 u8 8) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1176 85),Z6878,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2317 101),Z7833,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z462,(R Z5399 u56 56),Z462,Z462⟩,⟨(R u27 Z1399 27),Z7029,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3304⟩,⟨⟨(R u94 Z703 94),Z6156,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u16 Z1626 16),Z7234,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2698,Z3577⟩,⟨⟨(R u91 Z964 91),(R Z6723 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1970 37),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2900,Z3866⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4962 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1203,Z6908,Z1203,Z1203⟩,Z2374,(R Z3180 u30 30)⟩,⟨⟨Z510,(R Z5734 u56 56),Z510,Z510⟩,⟨(R u94 (R u85 Z1475 85) 94),Z7062,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,Z2568,Z3352⟩,⟨⟨(R u16 Z733 16),Z6270,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z7275 u44 44) u108 108),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u101 (R u85 Z2745 85) 101),Z3691⟩,⟨⟨Z1008,Z6752,Z1008,Z1008⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7682,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2935 121),(R Z4107 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27511 ok27511)
